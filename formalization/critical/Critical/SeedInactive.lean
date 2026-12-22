import Critical.SeedMask

/-! A cell contributes only when its continuous amplitude is nonzero
somewhere on that cell. Equality of the physical operators implies
equality of their damped resolvents and their projected traces, with
no identification of the chosen eigenbases. -/
noncomputable section
namespace Critical.Seed.CellsData
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ} (b : CellsData Z n)

def event (i : Fin n) : Set Z := {ω | ∃ z, b.label z = i ∧ b.m ω z ≠ 0}

theorem event_measurable (i : Fin n) : MeasurableSet (b.event i) := by
  letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
  letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
  let S := {g : C(UnitTorus, ℝ) | ∃ z, b.label z = i ∧ g z ≠ 0}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro g ⟨z,hz,hg⟩
    have hu : IsOpen {f : C(UnitTorus, ℝ) | f z ≠ 0} :=
      (isClosed_eq (continuous_eval_const z) (continuous_const (y := (0:ℝ)))).isOpen_compl
    exact Filter.mem_of_superset (hu.mem_nhds hg) fun _ hh => ⟨z,hz,hh⟩
  exact ho.measurableSet.preimage b.m_meas

variable (l : CutLayer Z n) (hk : l.K = b.K)
include hk

theorem sample_eq (i : Fin n) (x : Cells.Mask n) {ω : Z} (hω : ω ∉ b.event i) :
    (l.sample (Function.update x i true)).A ω =
      (l.sample (Function.update x i false)).A ω := by
  have hm : l.K (Function.update x i true) ω = l.K (Function.update x i false) ω := by
    rw [hk]
    exact b.inactive i x ω (fun z hz => by
      by_contra hn
      exact hω ⟨z,hz,hn⟩)
  have he : l.U (Function.update x i true) ω = l.U (Function.update x i false) ω := by
    rw [CutLayer.U,CutLayer.U,hm]
  apply LinearMap.ext
  intro u
  simp only [Sample.apply,CutLayer.sample,he]

variable (μ : Measure Z) [IsFiniteMeasure μ]

theorem R_eq (i : Fin n) (x : Cells.Mask n) {ω : Z} (hω : ω ∉ b.event i) :
    (l.layer μ).level.R (Function.update x i true) ω =
      (l.layer μ).level.R (Function.update x i false) ω := by
  have hh := (l.sample (Function.update x i true)).damped_spec ω
  rw [b.sample_eq l hk i x hω] at hh
  exact hh.unique ((l.sample (Function.update x i false)).damped_spec ω)

theorem nuc_eq_zero (i : Fin n) (x : Cells.Mask n) {ω : Z} (hω : ω ∉ b.event i) :
    nuc ((l.layer μ).level.R (Function.update x i true) ω -
      (l.layer μ).level.R (Function.update x i false) ω) = 0 := by
  rw [b.R_eq l hk μ i x hω,sub_self,nuc_zero]

theorem trace_eq (i : Fin n) (x : Cells.Mask n) (N : ℝ) {ω : Z} (hω : ω ∉ b.event i) :
    (l.layer μ).level.Y N (Function.update x i true) ω =
      (l.layer μ).level.Y N (Function.update x i false) ω :=
  (l.layer μ).level.congr N (l.layer μ).level _ _ ω (b.R_eq l hk μ i x hω)

theorem siteMean_eq (i : Fin n) (x : Cells.Mask n) :
    siteMean μ (l.layer μ).level.R i x =
      ∫ ω in b.event i, nuc ((l.layer μ).level.R (Function.update x i true) ω -
        (l.layer μ).level.R (Function.update x i false) ω) ∂μ := by
  rw [siteMean,nuclearMean,← integral_indicator (b.event_measurable i)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : ω ∈ b.event i
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_not_mem hω]
    exact b.nuc_eq_zero l hk μ i x hω

theorem traceMean_difference (i : Fin n) (x : Cells.Mask n) (N : ℝ) :
    Cells.difference (traceMean μ ((l.layer μ).level.Y N)) i x =
      ∫ ω in b.event i, (l.layer μ).level.Y N (Function.update x i true) ω -
        (l.layer μ).level.Y N (Function.update x i false) ω ∂μ := by
  rw [Cells.difference,traceMean,traceMean,add_sub_add_left_eq_sub,
    ← integral_sub ((l.layer μ).level.integrable N _) ((l.layer μ).level.integrable N _),
    ← integral_indicator (b.event_measurable i)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : ω ∈ b.event i
  · rw [Set.indicator_of_mem hω]
  · rw [Set.indicator_of_not_mem hω,b.trace_eq l hk μ i x N hω,sub_self]

end Critical.Seed.CellsData

