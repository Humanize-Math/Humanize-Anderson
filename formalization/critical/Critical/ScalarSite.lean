import Critical.ScalarLevel
import Critical.SeedSite

/-! Charge the exceptional sites after both inverse factors have been paid. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} (μ : Measure Z)
  [IsProbabilityMeasure μ] (l : CutLayer Z n) (b : CellsData Z n)
  (E : Fin n → Set UnitTorus) (A δ : ℝ)

private theorem scalar_integrable (e : Regions n l.t) (N : ℝ) (ha : 0 ≤ A)
    (x : Cells.Mask n)
    (ho : ∀ ω, TraceOverlap (fun i => weight (e.E i) A δ l.t (l.sample x) ω)
      (1+((l.layer μ).level.Y N x ω)) (e.price δ A)) (i : Fin n) :
    Integrable (weight (e.E i) A δ l.t (l.sample x)) μ := by
  have hh := ((integrable_const (1:ℝ)).add ((l.layer μ).level.integrable N x)).const_mul
    (e.price δ A)
  refine hh.mono' (weight_measurable _ (e.measurable i) _ _ l.time _).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (weight_nonneg _ ha _ _ _ _)]
  exact (Finset.single_le_sum (f := fun a => weight (e.E a) A δ l.t (l.sample x) ω)
    (fun _ _ => weight_nonneg _ ha _ _ _ _) (Finset.mem_univ i)).trans (ho ω).bound

theorem scalar_compared {β N t p err σ : ℝ} (hσ : 0 < σ)
    {D : Fin n → Cells.Mask n → ℝ}
    (hh : ∀ i x, 0 ≤ D i x ∧ D i x ≤ σ⁻¹^2*siteMean μ (l.layer μ).level.R i x) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (loss : Loss) (hk : l.K = b.K) (e : Regions n l.t)
    (hc : e.price δ A ≤ loss.factor N * l.t⁻¹) (ha : 0 ≤ A)
    (h₀ : 0 ≤ err) (he : (∑ _ : Fin n, σ⁻¹^2 * err) ≤ Real.exp (-N))
    (hD : ∀ i, μ.real (b.event i) ≤ p)
    (hq : ∃ q : ActiveRadius β N, q.w^2 = l.t ∧ q.p = p)
    (hs : Local μ l b e.E A δ err)
    (ho : ∀ x ω, TraceOverlap (fun i => weight (e.E i) A δ l.t (l.sample x) ω)
      (1+((l.layer μ).level.Y N x ω)) (e.price δ A)) :
    loss.Local σ β N l.t (traceMean μ ((l.layer μ).level.Y N))
      D t := by
  obtain ⟨q,hq,rfl⟩ := hq
  have hm (i x) := weight_measurable _ (e.measurable i) A δ l.time (l.sample x)
  have hi (i x) := scalar_integrable μ l A δ e N ha x (ho x) i
  have hu (i : Fin n) : expense μ l b i = siteMean μ (l.layer μ).level.R i :=
    funext fun x => (b.siteMean_eq l hk μ i x).symm
  let v := reference (l.layer μ).level N ht b.event
    (fun i x => weight (e.E i) A δ l.t (l.sample x)) (fun _ => err)
    q.probability.1 b.event_measurable hD hm hi
    (fun _ _ _ => weight_nonneg _ ha _ _ _ _) ho
    (fun i => by rw [← hu]; exact hs t ht i)
  let y := v.times (sq_pos_of_pos (inv_pos.mpr hσ)) ht (fun _ => h₀) hh
  refine ⟨q,_,_,y,hq,le_rfl,?_,he⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

end Critical.Seed
