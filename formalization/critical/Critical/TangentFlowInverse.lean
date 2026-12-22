import Critical.TangentFlowForms
import FixedMass.QuadraticTightnessTerminalApproximation


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowInverseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

/-! Uniform continuation through either endpoint of a smooth arc.
The invertibility radius depends only on the norm of the effective
potential at the current cutoff. -/

variable {U G F : Op}

theorem effective_resolves (h : IsUnit (1 - U*G)) :
    (1-U*G)*effectivePotential G U = U := by
  rw [effectivePotential,← mul_assoc,Ring.mul_inverse_cancel _ h,one_mul]

theorem effective_symmetric (h : IsUnit (1 - U*G))
    (hu : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ) (hg : ∀ x y, ⟪G x,y⟫_ℂ = ⟪x,G y⟫_ℂ)
    (x y : H) :
    ⟪effectivePotential G U x,y⟫_ℂ = ⟪x,effectivePotential G U y⟫_ℂ := by
  let V := effectivePotential G U
  have he (f : H) : U (f + G (V f)) = V f := by
    have hh := congrArg (fun T => T f) (effective_resolves h)
    change V f - U (G (V f)) = U f at hh
    rw [map_add,← hh,sub_add_cancel]
  have hs := hu (x + G (V x)) (y + G (V y))
  rw [he,he,inner_add_right,inner_add_left,hg] at hs
  exact add_right_cancel hs

theorem near_inverse {B : ℝ} (h : IsUnit (1-U*G))
    (hb : ‖effectivePotential G U‖ ≤ B) (hF : B * ‖F-G‖ ≤ 1/2) :
    IsUnit (1-U*F) ∧ ‖effectivePotential F U‖ ≤ 2*B := by
  let Z := effectivePotential G U * (F - G)
  have hz : ‖Z‖ ≤ 1/2 :=
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans hF)
  have hi := isUnit_one_sub_of_norm_lt_one (hz.trans_lt (by norm_num))
  have he : 1 - U*F = (1-U*G)*(1-Z) := by
    rw [mul_sub,mul_one,show Z = effectivePotential G U * (F - G) from rfl,← mul_assoc,effective_resolves h,mul_sub]
    abel
  have hf : IsUnit (1-U*F) := by rw [he]; exact h.mul hi
  refine ⟨hf,?_⟩
  have hs := effectivePotential_sub_of_cutoff_change h hf
  have hl := norm_add_le (effectivePotential F U - effectivePotential G U) (effectivePotential G U)
  rw [sub_add_cancel,hs] at hl
  have ht := (norm_mul_le Z (effectivePotential F U)).trans
    (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  have hp := hl.trans (add_le_add ht hb)
  linarith only [hp]


end Critical.Tangent.Cubic
