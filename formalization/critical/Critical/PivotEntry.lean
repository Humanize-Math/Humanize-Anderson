import Critical.ClockProfileModes
import Critical.PivotReadings
import Critical.ContactEighthState

/-! Taking the Fourier mean and the derivative of the zero-mode
variance on the original probability space. The second row pairs
the insertion with the centered field. -/
noncomputable section
namespace Critical.Tangent.Match
open PAM4D FixedMass MeasureTheory Modes Readout Trajectory.FirstContact TwoLoop.Physical
open scoped FixedMass InnerProductSpace
local instance rowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {μ : Measure Z} {δ M : ℝ}
    {T : Z → Velocity E →ₗ[ℝ] UnitTorusOperator}

def average (h : ∀ x, Integrable (fun z => T z x) μ) (k : Grid 4) : Row E where
  toFun x := ∫ z, obs k (T z x) ∂μ
  map_add' x y := by
    simp only [map_add]
    exact integral_add ((obs k).integrable_comp (h x)) ((obs k).integrable_comp (h y))
  map_smul' c x := by simp only [map_smul,RingHom.id_apply,integral_smul]

variable (t : Contact Z δ)

def constantMode (z : Z) := obs 0 (t.field z)

theorem constant_bound (hM : 0 ≤ M) (h : ∀ z, ‖t.b.V z‖ ≤ M) :
    Measurable (constantMode t) ∧ ∃ C : ℝ, ∀ z, ‖constantMode t z‖ ≤ C := by
  let e := torusOperatorMode 1 (0:Grid 4)
  refine ⟨Complex.continuous_re.measurable.comp
    ((innerSL ℂ e).measurable.comp (t.field_meas e)),⟨‖e‖*((M+M*(t.S/δ)*M)*‖e‖),?_⟩⟩
  intro z
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm e (t.field z e)).trans
    (mul_le_mul_of_nonneg_left (t.field_bound hM h e z) (norm_nonneg _)))

theorem mixed (hM : 0 ≤ M) (h : ∀ z, ‖t.b.V z‖ ≤ M)
    (hi : ∀ x, Integrable (fun z => T z x) μ) (x : Velocity E) :
    Integrable (fun z => constantMode t z * obs 0 (T z x)) μ := by
  obtain ⟨hm,hb⟩ := constant_bound t hM h
  exact ((obs 0).integrable_comp (hi x)).bdd_mul hm.aestronglyMeasurable hb

def joint (hM : 0 ≤ M) (h : ∀ z, ‖t.b.V z‖ ≤ M)
    (hi : ∀ x, Integrable (fun z => T z x) μ) : Row E where
  toFun x := ∫ z, constantMode t z * obs 0 (T z x) ∂μ
  map_add' x y := by
    simp only [map_add,mul_add]
    exact integral_add (mixed t hM h hi x) (mixed t hM h hi y)
  map_smul' c x := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,mul_left_comm (constantMode t _)
      c,integral_const_mul]

def variance (ν : Measure Z) (hM : 0 ≤ M) (h : ∀ z, ‖t.b.V z‖ ≤ M)
    (hi : ∀ x, Integrable (fun z => T z x) μ) : Row E :=
  (2:ℝ) • (joint t hM h hi - (∫ z, constantMode t z ∂ν) • average hi 0)

theorem centered (ν : Measure Z) (hM : 0 ≤ M) (h : ∀ z, ‖t.b.V z‖ ≤ M)
    (hi : ∀ x, Integrable (fun z => T z x) μ) (x : Velocity E) :
    variance t ν hM h hi x = 2 * ∫ z,
      (constantMode t z - ∫ u, constantMode t u ∂ν) * obs 0 (T z x) ∂μ := by
  simp only [sub_mul]
  rw [integral_sub (mixed t hM h hi x) (((obs 0).integrable_comp (hi x)).const_mul _),
    integral_const_mul]
  rfl

end Critical.Tangent.Match
