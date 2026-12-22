import Critical.LocalRefreshLaw
import Critical.CubeJump

/-! The Hermitian nuclear cost and the spectral majorant as measurable
functions of a mask, the recomputed inputs, and the untouched reference.
No choice of eigenvectors is made on the refreshed space. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 180000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

abbrev Experiment (j k : ℕ) := Cells.Mask k × Tape j × Tape j

variable (t : Fin (r.tiles j).n)

def pairData (n : ℝ) (p : Twin Ω) :=
  (m.refresh W φ i r j t n p,m.raw W φ i r j p.1)

theorem measurable_pairData (n : ℝ) : Measurable (m.pairData W φ i r j t n) :=
  (m.refresh_measurable W φ i r j t n).prodMk ((m.raw_measurable W φ i r j).comp measurable_fst)

def pairLaw (n p₀ : ℝ) : Measure (Experiment j (r.tiles j).n) :=
  mix ((twin P).map (m.pairData W φ i r j t n)) (r.tiles j).n p₀

theorem pair_probability (n : ℝ) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (m.pairLaw W φ i r j t n p₀) := by
  haveI := isProbabilityMeasure_map
    ((m.measurable_pairData W φ i r j t n).aemeasurable (μ := twin P))
  exact mix_probability _ _ hp

def jumpCost (z : Experiment j (r.tiles j).n) :=
  nuc (Cube.jump (m.staged i r B c d a hn j j) z.1 t z.2.1)

def price := (m.staged i r B c d a hn j j).cost + (m.staged i r B c d a hn j j).cost

def spectralCost (E : Set UnitTorus) (A δ : ℝ) (z : Experiment j (r.tiles j).n) :=
  (m.event i r B c d a hn j t).indicator
    (fun _ => Seed.weight E A δ (r.t (j+1)) ((m.staged i r B c d a hn j j).sample z.1) z.2.2)
    z.2.1

theorem jumpCost_measurable : Measurable (m.jumpCost i r B c d a hn j t) := by
  let l := m.staged i r B c d a hn j j
  let f (x : Cells.Mask (r.tiles j).n) (z : Tape j × Tape j) := nuc (Cube.jump l x t z.1)
  change Measurable (Function.uncurry f)
  apply Seed.joint
  intro x
  exact ((l.sample (Function.update x t true)).damped_cost_measurable
    (l.sample (Function.update x t false))).comp (measurable_fst : Measurable (Prod.fst : Tape j × Tape j → Tape j))

theorem jumpCost_bound (z : Experiment j (r.tiles j).n) :
    m.jumpCost i r B c d a hn j t z ∈ Set.Icc 0 (m.price i r B c d a hn j) := by
  let l := m.staged i r B c d a hn j j
  let v := l.layer (Measure.dirac z.2.1)
  let x := Function.update z.1 t true
  let y := Function.update z.1 t false
  have h := v.difference x y z.2.1
  obtain ⟨hl,hu⟩ := (l.sample x).damped_nuclear (l.sample y) rfl z.2.1 h.nuclear
  exact ⟨hl.nonneg,hu.trans h.nuc_le⟩

theorem jumpCost_inactive (z : Experiment j (r.tiles j).n)
    (hz : z.2.1 ∉ m.event i r B c d a hn j t) : m.jumpCost i r B c d a hn j t z = 0 :=
  (m.panel i r B c d a hn j j).nuc_eq_zero (m.staged i r B c d a hn j j) rfl
    (Measure.dirac z.2.1) t z.1 hz

theorem spectralCost_nonneg (E : Set UnitTorus) {A : ℝ} (ha : 0 ≤ A) (δ : ℝ)
    (z : Experiment j (r.tiles j).n) :
    0 ≤ m.spectralCost i r B c d a hn j t E A δ z := by
  unfold spectralCost
  by_cases h : z.2.1 ∈ m.event i r B c d a hn j t
  · rw [Set.indicator_of_mem h]; exact weight_nonneg E ha _ _ _ _
  · rw [Set.indicator_of_not_mem h]

theorem spectralCost_measurable {E : Set UnitTorus} (hE : MeasurableSet E) (A δ : ℝ) :
    Measurable (m.spectralCost i r B c d a hn j t E A δ) := by
  let l := m.staged i r B c d a hn j j
  let D := m.event i r B c d a hn j t
  let g (x : Cells.Mask (r.tiles j).n) (z : Tape j × Tape j) :=
    (Prod.fst ⁻¹' D).indicator (fun z => Seed.weight E A δ (r.t (j+1)) (l.sample x) z.2) z
  have he : m.spectralCost i r B c d a hn j t E A δ = Function.uncurry g := by
    funext z
    dsimp only [spectralCost,Function.uncurry,g]
    by_cases hz : z.2.1 ∈ m.event i r B c d a hn j t
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z.2 ∈ Prod.fst ⁻¹' D from hz)]
    · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem (show z.2 ∉ Prod.fst ⁻¹' D from hz)]
  rw [he]
  exact Seed.joint (f := g) (fun x =>
    ((weight_measurable E hE A δ (r.pos _) (l.sample x)).comp measurable_snd).indicator
      ((m.event_measurable i r B c d a hn j t).preimage measurable_fst))

variable {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)

include hp in
private theorem integrate_pair (n : ℝ) (F : Experiment j (r.tiles j).n → ℝ)
    (hf : Measurable F) (hi : ∀ x, Integrable (fun p => F (x,m.pairData W φ i r j t n p))
      (twin P)) :
    Integrable F (m.pairLaw W φ i r j t n p₀) ∧
    (∫ z, F z ∂m.pairLaw W φ i r j t n p₀) =
      Cells.mean (fun x => ∫ p, F (x,m.pairData W φ i r j t n p) ∂twin P) p₀ := by
  let f (x : Cells.Mask (r.tiles j).n) (v : Tape j × Tape j) := F (x,v)
  have hm (x) : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  have hg := (m.measurable_pairData W φ i r j t n).aemeasurable (μ := twin P)
  have h := Seed.mixed hp hm (fun x =>
    (integrable_map_measure (hm x).aestronglyMeasurable hg).mpr (hi x))
  exact ⟨h.1,h.2.trans (congrArg (fun q => Cells.mean q p₀)
    (funext fun x => integral_map hg (hm x).aestronglyMeasurable))⟩

include hp in
theorem jumpCost_integral :
    Integrable (m.jumpCost i r B c d a hn j t) (m.pairLaw W φ i r j t n p₀) ∧
    (∫ z, m.jumpCost i r B c d a hn j t z ∂m.pairLaw W φ i r j t n p₀) =
      Cells.mean (fun x => ∫ p in m.alarmSet W φ i r B c d a hn j t,
        m.sourceCost W φ i r B c d a hn j t x p ∂twin P) p₀ := by
  have hm := m.jumpCost_measurable i r B c d a hn j t
  have hi (x : Cells.Mask (r.tiles j).n) : Integrable
      (fun p => m.jumpCost i r B c d a hn j t (x,m.pairData W φ i r j t n p)) (twin P) := by
    refine (integrable_const (m.price i r B c d a hn j)).mono'
      (hm.comp (measurable_const.prodMk
        (m.measurable_pairData W φ i r j t n))).aestronglyMeasurable ?_
    apply ae_of_all
    intro p
    have hh := m.jumpCost_bound i r B c d a hn j t (x,m.pairData W φ i r j t n p)
    exact (Real.norm_of_nonneg hh.1).trans_le hh.2
  obtain ⟨h₁,h₂⟩ := m.integrate_pair W φ i r j t hp n _ hm hi
  refine ⟨h₁,h₂.trans (congrArg (fun q => Cells.mean q p₀) (funext fun x => ?_))⟩
  rw [← integral_indicator (m.alarmSet_measurable W φ i r B c d a hn j t)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hh : p ∈ m.alarmSet W φ i r B c d a hn j t
  · exact (Set.indicator_of_mem hh (m.sourceCost W φ i r B c d a hn j t x)).symm
  · rw [Set.indicator_of_not_mem hh]
    exact m.jumpCost_inactive i r B c d a hn j t _ hh

include hp in
theorem spectralCost_integral {E : Set UnitTorus} (hE : MeasurableSet E) (A δ : ℝ)
    (hi : ∀ x, Integrable (Seed.weight E A δ (r.t (j+1))
      ((m.staged i r B c d a hn j j).sample x)) ((supply P).map (m.data W φ i r j))) :
    Integrable (m.spectralCost i r B c d a hn j t E A δ) (m.pairLaw W φ i r j t n p₀) ∧
    (∫ z, m.spectralCost i r B c d a hn j t E A δ z ∂m.pairLaw W φ i r j t n p₀) =
      Cells.mean (fun x => ∫ p in m.alarmSet W φ i r B c d a hn j t,
        m.referenceCost W φ i r B c d a hn j E A δ x p ∂twin P) p₀ := by
  have he (x : Cells.Mask (r.tiles j).n) :
      (fun p => m.spectralCost i r B c d a hn j t E A δ (x,m.pairData W φ i r j t n p)) =
        (m.alarmSet W φ i r B c d a hn j t).indicator (m.referenceCost W φ i r B c d a hn j E A δ x) := by
    funext p
    dsimp only [spectralCost,pairData]
    by_cases hz : p ∈ m.alarmSet W φ i r B c d a hn j t
    · have h₀ : m.refresh W φ i r j t n p ∈ m.event i r B c d a hn j t := hz
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem h₀]
      rfl
    · have h₀ : m.refresh W φ i r j t n p ∉ m.event i r B c d a hn j t := hz
      rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem h₀]
  have hi' (x : Cells.Mask (r.tiles j).n) :
      Integrable (fun p => m.spectralCost i r B c d a hn j t E A δ
        (x,m.pairData W φ i r j t n p)) (twin P) := by
    rw [he x]
    have hv := hi x
    rw [← m.reference_law W φ i r j] at hv
    have hg := (integrable_map_measure
      (weight_measurable _ hE A δ (r.pos _) _).aestronglyMeasurable
      ((m.raw_measurable W φ i r j).comp measurable_fst).aemeasurable).mp hv
    exact hg.indicator (m.alarmSet_measurable W φ i r B c d a hn j t)
  obtain ⟨h₁,h₂⟩ := m.integrate_pair W φ i r j t hp n _
    (m.spectralCost_measurable i r B c d a hn j t hE A δ) hi'
  refine ⟨h₁,h₂.trans (congrArg (fun q => Cells.mean q p₀) (funext fun x => ?_))⟩
  rw [← integral_indicator (m.alarmSet_measurable W φ i r B c d a hn j t)]
  exact integral_congr_ae (Eventually.of_forall fun p => congrFun (he x) p)

end Method
end Critical.Shield
