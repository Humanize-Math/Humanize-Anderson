import Critical.FastPairDelta

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

variable {R S U V C P : Op} {p q l σ : ℝ} {e : E₀}

/-- A physical insertion scaled to unit velocity, plus the derivative
from moving the reference along the same direction. -/
def movingPulse (R U P : Op) (σ : ℝ) : Op := σ⁻¹ • P - R*U*R

theorem pulse_symm (hR : Symmetric R) (hU : Symmetric U) (hP : Symmetric P) (σ : ℝ) :
    Symmetric (movingPulse R U P σ) := by
  intro f g
  simp only [movingPulse,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right]
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,hP,hR,hU,hR]

theorem moving_change (h : R-S = S*C*R) (g : R-S = R*C*S) (U V P : Op) (σ : ℝ) :
    movingPulse R U P σ - movingPulse S V (transport S C P) σ =
      movingPulse S V (transport S C P) σ*C*R + S*C*movingPulse R U P σ + S*(V-U)*R := by
  have he : (1-S*C)*R = S := by rw [sub_mul,one_mul,← h,sub_sub_cancel]
  have hg : R*(1-C*S) = S := by rw [mul_sub,mul_one,← mul_assoc,← g,sub_sub_cancel]
  apply flux_identity h
  rw [movingPulse,movingPulse,transport,transport,mul_sub (1-S*C) (σ⁻¹ • P),mul_smul_comm,
    sub_mul _ _ (1-C*S),
    smul_mul_assoc,← mul_assoc (1-S*C) (R*U),← mul_assoc (1-S*C) R,he,mul_assoc (S*U) R,
    hg,mul_sub S V,sub_mul (S*V) (S*U)]
  abel

theorem measured_moving (hR : Symmetric R) (hU : Symmetric U)
    (hu : U e = 0) (he : ‖e‖ = 1) (p σ : ℝ) (P : Op) :
    differential e p (movingPulse R U P σ) = σ⁻¹ * differential e p P -
      quadratic U (displacement e p R) (displacement e p R) := by
  have h₀ : U e = ((0:ℝ):ℂ) • e := by simp [hu]
  rw [quadratic_eq hR hU h₀ he]
  simp only [differential,movingPulse,entry,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,← Complex.coe_smul,
    inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul]
  ring

end Critical.LinearFlow.Meter

