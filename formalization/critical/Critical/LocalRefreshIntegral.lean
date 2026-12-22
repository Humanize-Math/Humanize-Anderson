import Critical.LocalRefreshRegion
import Critical.LocalRefreshSample

/-! Conditional spectral cost of the independent reference mask and
the two coupled insertions. The Bernoulli coordinate of the reference
is left free. Neither toggled state uses that coordinate. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable (t : Fin (r.tiles j).n)

def alarmSet : Set (Twin Ω) :=
  m.refresh W φ i r j t n ⁻¹' m.event i r B c d a hn j t

theorem alarmSet_measurable : MeasurableSet (m.alarmSet W φ i r B c d a hn j t) :=
  (m.event_measurable i r B c d a hn j t).preimage (m.refresh_measurable W φ i r j t n)

theorem alarmSet_independent (hn' : 1 ≤ n) (hj : j < r.k) :
    IndepFun ((m.alarmSet W φ i r B c d a hn j t).indicator (fun _ => (1:ℝ)))
      (m.raw W φ i r j ∘ Prod.fst) (twin P) := by
  let D := m.raw W φ i r j ⁻¹' m.event i r B c d a hn j t
  have hd : MeasurableSet D := (m.event_measurable i r B c d a hn j t).preimage
    (m.raw_measurable W φ i r j)
  have h : IndepFun Prod.fst Prod.snd (twin P) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod,Measure.map_snd_prod,
      measure_univ,one_smul]
    exact Measure.map_id
  refine (h.symm.comp ((measurable_const : Measurable (fun _ : ℕ → Ω => (1:ℝ))).indicator hd)
    (m.raw_measurable W φ i r j)).congr ?_ EventuallyEq.rfl
  filter_upwards [m.refresh_event W φ i r B c d a hn j t hn' hj] with p hp
  simp only [Function.comp_apply]
  by_cases h : p.2 ∈ D
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show p ∈ m.alarmSet W φ i r B c d a hn j t from hp.mpr h)]
  · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (show p ∉ m.alarmSet W φ i r B c d a hn j t from mt hp.mp h)]

theorem reference_law :
    (twin P).map (m.raw W φ i r j ∘ Prod.fst) = (supply P).map (m.data W φ i r j) := by
  rw [← Measure.map_map (m.raw_measurable W φ i r j) measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul,m.raw_law]

theorem reference_integral (hn' : 1 ≤ n) (hj : j < r.k)
    (f : Tape j → ℝ) (hf : Measurable f) :
    (∫ p in m.alarmSet W φ i r B c d a hn j t, f (m.raw W φ i r j p.1) ∂twin P) =
      (supply P).real (m.active W φ i r B c d a hn j t) *
        ∫ ω, f (m.data W φ i r j ω) ∂supply P := by
  let μ := (Seed.product P : Measure (ℕ → Ω))
  let D := m.raw W φ i r j ⁻¹' m.event i r B c d a hn j t
  have hd : MeasurableSet D := (m.event_measurable i r B c d a hn j t).preimage
    (m.raw_measurable W φ i r j)
  have hD : μ.real D = (supply P).real (m.active W φ i r B c d a hn j t) := by
    unfold D μ
    rw [m.active_eq,Measure.real,Measure.real,← Measure.map_apply
      (m.raw_measurable W φ i r j) (m.event_measurable i r B c d a hn j t),
      m.raw_law,Measure.map_apply (m.data_measurable W φ i r j)
        (m.event_measurable i r B c d a hn j t)]
  have he : (∫ u, f (m.raw W φ i r j u) ∂μ) = ∫ ω, f (m.data W φ i r j ω) ∂supply P := by
    unfold μ
    rw [← integral_map (m.raw_measurable W φ i r j).aemeasurable hf.aestronglyMeasurable,
      m.raw_law,integral_map (m.data_measurable W φ i r j).aemeasurable hf.aestronglyMeasurable]
  rw [← integral_indicator (m.alarmSet_measurable W φ i r B c d a hn j t)]
  calc
    _ = ∫ p : Twin Ω, f (m.raw W φ i r j p.1) * D.indicator (fun _ => (1:ℝ)) p.2 ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [m.refresh_event W φ i r B c d a hn j t hn' hj] with p hp
      by_cases h : p.2 ∈ D
      · rw [Set.indicator_of_mem h,Set.indicator_of_mem (show p ∈ m.alarmSet W φ i r B c d a hn j t from hp.mpr h),mul_one]
      · rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem (show p ∉ m.alarmSet W φ i r B c d a hn j t from mt hp.mp h),mul_zero]
    _ = _ := by
      rw [integral_prod_mul (fun u => f (m.raw W φ i r j u)) (D.indicator (fun _ => (1:ℝ))),
        integral_indicator_const _ hd,smul_eq_mul,mul_one,hD,he,mul_comm]

def sourceCost (x : Cells.Mask (r.tiles j).n) (p : Twin Ω) :=
  let v := m.refresh W φ i r j t n p
  let l := m.staged i r B c d a hn j j
  nuc ((l.sample (Function.update x t true)).damped v -
    (l.sample (Function.update x t false)).damped v)

def referenceCost (E : Set UnitTorus) (A δ : ℝ)
    (x : Cells.Mask (r.tiles j).n) (p : Twin Ω) :=
  Seed.weight E A δ (r.t (j+1)) ((m.staged i r B c d a hn j j).sample x)
    (m.raw W φ i r j p.1)

theorem expense_refresh (x : Cells.Mask (r.tiles j).n) :
    Seed.expense (supply P) (m.live W φ i r B c d a hn j) (m.cellsAt W φ i r B c d a hn j) t x =
      ∫ p in m.alarmSet W φ i r B c d a hn j t,
        m.sourceCost W φ i r B c d a hn j t x p ∂twin P := by
  let μ := (supply P).map (m.data W φ i r j)
  let l := m.staged i r B c d a hn j j
  let f (z : Tape j) := nuc ((l.sample (Function.update x t true)).damped z -
    (l.sample (Function.update x t false)).damped z)
  let D := m.event i r B c d a hn j t
  let g := D.indicator f
  haveI : IsProbabilityMeasure μ :=
    isProbabilityMeasure_map (m.data_measurable W φ i r j).aemeasurable
  have hf : Integrable f μ := (l.layer μ).level.cost _ _
  have hg : AEStronglyMeasurable g μ :=
    (hf.indicator (m.event_measurable i r B c d a hn j t)).aestronglyMeasurable
  have h₁ : ∫ ω, g (m.data W φ i r j ω) ∂supply P = ∫ z, g z ∂μ :=
    (integral_map (m.data_measurable W φ i r j).aemeasurable hg).symm
  have h₂ : ∫ p, g (m.refresh W φ i r j t n p) ∂twin P = ∫ z, g z ∂μ := by
    have hh : AEStronglyMeasurable g ((twin P).map (m.refresh W φ i r j t n)) := by
      rw [m.refresh_law]; exact hg
    rw [← integral_map (m.refresh_measurable W φ i r j t n).aemeasurable hh,m.refresh_law]
  rw [Seed.expense,← integral_indicator (CellsData.event_measurable _ t),
    ← integral_indicator (m.alarmSet_measurable W φ i r B c d a hn j t)]
  refine Eq.trans ?_ (h₁.trans (h₂.symm.trans ?_))
  · apply integral_congr_ae
    filter_upwards with ω
    have h : ω ∈ (m.cellsAt W φ i r B c d a hn j).event t ↔ m.data W φ i r j ω ∈ D :=
      Set.ext_iff.mp (m.active_eq W φ i r B c d a hn j t) ω
    unfold g
    by_cases hω : m.data W φ i r j ω ∈ D
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem (h.mpr hω)]
      simp only [f,l,m.same_damped W φ i r B c d a hn j ω]
    · rw [Set.indicator_of_not_mem hω,Set.indicator_of_not_mem (mt h.mp hω)]
  · rfl

variable (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ)

theorem gain_refresh (hn' : 1 ≤ n) (hj : j < r.k) (hE : MeasurableSet (E t)) (p₀ : ℝ) :
    Seed.gain (supply P) (m.live W φ i r B c d a hn j) (m.cellsAt W φ i r B c d a hn j)
      E A δ t p₀ =
    Cells.mean (fun x => ∫ p in m.alarmSet W φ i r B c d a hn j t,
      m.referenceCost W φ i r B c d a hn j (E t) A δ x p ∂twin P) p₀ := by
  rw [Seed.gain,Cells.mean,Cells.mean,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := m.reference_integral W φ i r B c d a hn j t hn' hj _
    (weight_measurable _ hE A δ (r.pos (j+1)) ((m.staged i r B c d a hn j j).sample x))
  simp_rw [m.same_weight W φ i r B c d a hn j] at h
  unfold referenceCost
  exact Eq.trans (mul_left_comm _ _ _) (congrArg (Cells.weight x p₀ * ·) h.symm)

def Refreshed (err : ℝ) : Prop :=
  ∀ p₀ ∈ Set.Icc (0:ℝ) 1, ∀ t : Fin (r.tiles j).n, Nonempty (SiteAverage
    (Cells.mean (fun x => ∫ p in m.alarmSet W φ i r B c d a hn j t,
      m.sourceCost W φ i r B c d a hn j t x p ∂twin P) p₀)
    (Cells.mean (fun x => ∫ p in m.alarmSet W φ i r B c d a hn j t,
      m.referenceCost W φ i r B c d a hn j (E t) A δ x p ∂twin P) p₀) err)

theorem local_of_refresh (hn' : 1 ≤ n) (hj : j < r.k) (hE : ∀ t, MeasurableSet (E t))
    {err : ℝ} (h : m.Refreshed W φ i r B c d a hn j E A δ err) :
    Seed.Local (supply P) (m.live W φ i r B c d a hn j) (m.cellsAt W φ i r B c d a hn j)
      E A δ err := by
  intro p₀ hp₀ t
  rw [m.gain_refresh W φ i r B c d a hn j t E A δ hn' hj (hE t),
    funext (m.expense_refresh W φ i r B c d a hn j t)]
  exact h p₀ hp₀ t

end Method
end Critical.Shield
