import Critical.AnnulusPointBudget
import Critical.AnnulusEvenRow


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointEvenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2



open Shield.Method.Vary.Gauge.Shot
local notation "State" => Trajectory.Body
variable (z : Y)
local notation "X" => UnitTorus × UnitTorus


theorem sandwich_budget (hu : a.S ≤ 1) {M : ℝ} (hm : ‖a.b.V z‖ ≤ M)
    (v : State) (D : Op) :
    ‖sandwich a z v D‖ ≤ (4/β^2 / a.S) * (8*(β+M+1)*‖Trajectory.Body.kinetic v‖ + ‖D‖) := by
  have ha := a.positive
  have hb := a.pos
  have hn := (norm_nonneg _).trans hm
  have hp := a.base_pos
  have hg : ‖a.G z‖ ≤ a.S/β := (a.solve z).choose_spec.2
  have hl : ‖a.a.L a.s‖ ≤ a.S⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hx : (a.base^2)⁻¹ ≤ 4/a.S^2 := by
    rw [←one_div, div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (pow_le_pow_left₀ ha.le (base_lower a hu) 2).trans_eq (by ring)
  have he : 1 + (‖a.b.V z‖+‖a.a.L a.s‖)*‖a.G z‖ ≤ (β+M+1)/β := by
    refine (add_le_add le_rfl (mul_le_mul (add_le_add hm hl) hg (norm_nonneg _)
      (by positivity))).trans ?_
    field_simp
    apply div_le_div_of_nonneg_right _ hb.le
    nlinarith only [mul_le_of_le_one_right hn hu]
  rw [sandwich]
  refine (norm_smul_le ((-(a.base^2)⁻¹:ℝ):ℂ)
    (a.G z * (insertion a z v + D * a.G z))).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (a.base^2)⁻¹)]
  refine (mul_le_mul hx ((norm_mul_le _ _).trans (mul_le_mul hg
    ((norm_add_le _ _).trans (add_le_add ((insertion_norm a z v).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hg.trans
        (div_le_div_of_nonneg_right hu hb.le)) (norm_nonneg _)))))
    (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

end Critical.Tangent.Reading
