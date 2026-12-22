import Critical.ScalarSite
import Critical.ScalarCost
import Critical.DampedRun

/-! No replacement of the actual activation probabilities by a common
exponential upper bound. The error here is the error before changing damping. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} (μ : Measure Z)
  (l : CutLayer Z n) (b : CellsData Z n)
  (A δ : ℝ)

def peak (μ : Measure Z) (b : CellsData Z n) :=
  sSup (Set.range fun i => μ.real (b.event i))

theorem peak_nonneg : 0 ≤ peak μ b := by
  apply Real.sSup_nonneg
  rintro _ ⟨i,rfl⟩
  exact measureReal_nonneg

theorem prob_le_peak (i : Fin n) : μ.real (b.event i) ≤ peak μ b :=
  le_csSup (Set.finite_range _).bddAbove ⟨i,rfl⟩

theorem peak_eq (hp : 0 < n) {p : ℝ} (h : ∀ i, μ.real (b.event i) = p) :
    peak μ b = p := by
  letI : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  simp [peak,h]

variable [IsProbabilityMeasure μ]

theorem layer_sites {N t err σ F : ℝ} (hσ : 0 < σ)
    {D : Fin n → Cells.Mask n → ℝ}
    (hh : ∀ i x, 0 ≤ D i x ∧ D i x ≤ σ⁻¹^2*siteMean μ (l.layer μ).level.R i x)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hk : l.K = b.K) (e : Regions n l.t)
    (hc : e.price δ A ≤ F * l.t⁻¹) (ha : 0 ≤ A) (h₀ : 0 ≤ err)
    (hs : Local μ l b e.E A δ err)
    (ho : ∀ x ω, TraceOverlap (fun i => weight (e.E i) A δ l.t (l.sample x) ω)
      (1+((l.layer μ).level.Y N x ω)) (e.price δ A)) :
    Nonempty (SiteEstimate (traceMean μ ((l.layer μ).level.Y N)) D t
      (σ⁻¹^2 * F * (l.t⁻¹ * peak μ b)) (σ⁻¹^2 * (n * err))) := by
  have hm (i x) := weight_measurable _ (e.measurable i) A δ l.time (l.sample x)
  have hi (i x) : Integrable (weight (e.E i) A δ l.t (l.sample x)) μ := by
    have hu := ((integrable_const (1:ℝ)).add ((l.layer μ).level.integrable N x)).const_mul
      (e.price δ A)
    refine hu.mono' (hm i x).aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_of_nonneg (weight_nonneg _ ha _ _ _ _)]
    exact (Finset.single_le_sum (f := fun a => weight (e.E a) A δ l.t (l.sample x) ω)
      (fun _ _ => weight_nonneg _ ha _ _ _ _) (Finset.mem_univ i)).trans (ho x ω).bound
  have hu (i : Fin n) : expense μ l b i = siteMean μ (l.layer μ).level.R i :=
    funext fun x => (b.siteMean_eq l hk μ i x).symm
  let v := reference (l.layer μ).level N ht b.event
    (fun i x => weight (e.E i) A δ l.t (l.sample x)) (fun _ => err)
    (peak_nonneg μ b) b.event_measurable (prob_le_peak μ b) hm hi
    (fun _ _ _ => weight_nonneg _ ha _ _ _ _) ho
    (fun i => by rw [← hu]; exact hs t ht i)
  let y := v.times (sq_pos_of_pos (inv_pos.mpr hσ)) ht (fun _ => h₀) hh
  refine ⟨{ y with relative := ?_, additive := ?_ }⟩
  · change σ⁻¹^2 * e.price δ A * peak μ b ≤ _
    rw [← mul_assoc _ l.t⁻¹, mul_assoc (σ⁻¹^2) F]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
      (peak_nonneg μ b)
  · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using y.additive

end Critical.Seed
