import Critical.SeedReference
import Critical.SeedInactive
import Critical.SeedOverlap
import Critical.SeedWeight
import Critical.SeedActivation

/-! The reference cost is computed from the actual partially inserted
Hamiltonian. Only active cells contribute on the source side. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {n : ℕ} (μ : Measure Z)
  [IsProbabilityMeasure μ] (l : CutLayer Z n) (b : CellsData Z n)
  (E : Fin n → Set UnitTorus) (A δ : ℝ)

def expense (i : Fin n) (x : Cells.Mask n) :=
  ∫ ω in b.event i, nuc (((l.sample (Function.update x i true)).damped ω) -
    ((l.sample (Function.update x i false)).damped ω)) ∂μ

def gain (i : Fin n) (t : ℝ) :=
  μ.real (b.event i) * Cells.mean (fun x =>
    ∫ ω, weight (E i) A δ l.t (l.sample x) ω ∂μ) t

def Local (err : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, Nonempty (SiteAverage
    (Cells.mean (expense μ l b i) t) (gain μ l b E A δ i t) err)

private theorem integrable_weight (e : Regions n l.t) (N : ℝ) (ha : 0 ≤ A)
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

theorem compared {β N t p err : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (loss : Loss) (hk : l.K = b.K) (e : Regions n l.t)
    (hc : e.price δ A ≤ loss.factor N * l.t⁻¹) (ha : 0 ≤ A)
    (he : (∑ _ : Fin n, err) ≤ Real.exp (-N))
    (hD : ∀ i, μ.real (b.event i) ≤ p)
    (hq : ∃ q : ActiveRadius β N, q.w^2 = l.t ∧ q.p = p)
    (hs : Local μ l b e.E A δ err)
    (ho : ∀ x ω, TraceOverlap (fun i => weight (e.E i) A δ l.t (l.sample x) ω)
      (1+((l.layer μ).level.Y N x ω)) (e.price δ A)) :
    loss.Comparison β N l.t (traceMean μ ((l.layer μ).level.Y N))
      (siteMean μ (l.layer μ).level.R) t := by
  obtain ⟨q,hq,rfl⟩ := hq
  have hm (i x) := weight_measurable _ (e.measurable i) A δ l.time (l.sample x)
  have hi (i x) := integrable_weight μ l A δ e N ha x (ho x) i
  have hu (i : Fin n) : expense μ l b i = siteMean μ (l.layer μ).level.R i :=
    funext fun x => (b.siteMean_eq l hk μ i x).symm
  let v := reference (l.layer μ).level N ht b.event
    (fun i x => weight (e.E i) A δ l.t (l.sample x)) (fun _ => err)
    q.probability.1 b.event_measurable hD hm hi
    (fun _ _ _ => weight_nonneg _ ha _ _ _ _) ho
    (fun i => by rw [← hu]; exact hs t ht i)
  exact ⟨q,_,_,v,hq,le_rfl,hc,he⟩

end Critical.Seed
