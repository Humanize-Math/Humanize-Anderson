import FixedMass.PhysicalThirdDefectIntervalSource
import FixedMass.PhysicalThirdTreeClockBounds
import FixedMass.CumulantNormAlgebra

/-! Quantitative contribution of the massive heat defect and of the
variation of the squared covariance coefficient. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem ordinaryThirdDefect_extraSources_norm_le {R m τ : ℝ} (hR : 0 < R)
    (hm : 0 ≤ m) (hτ : 0 ≤ τ) (b db : ℂ)
    {E W dW : (Fin 5 → UnitTorus) → ℂ} (hE : Integrable E) (hW : Integrable W) (hdW : Integrable dW) :
    ordinaryCumulantNorm 3 R (fun z ↦ E z+((Real.exp (-(m*τ)) : ℂ)-1)*b^2*dW z-2*b*db*W z) ≤
      ordinaryCumulantNorm 3 R E+(m*τ*‖b‖^2+2*‖b‖*‖db‖)*
        (ordinaryCumulantNorm 3 R W+ordinaryCumulantNorm 3 R dW) := by
  let p := 4-2*(3:ℤ)
  let c : ℂ := ((Real.exp (-(m*τ)) : ℂ)-1)*b^2
  let d : ℂ := -2*b*db
  have hC : ‖c‖ ≤ m*τ*‖b‖^2 := by
    have he : |Real.exp (-(m*τ))-1| ≤ m*τ := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hm hτ))))]
      linarith only [Real.add_one_le_exp (-(m*τ))]
    change ‖((Real.exp (-(m*τ)) : ℂ)-1)*b^2‖ ≤ _
    rw [norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  have hD : ‖d‖ = 2*‖b‖*‖db‖ := by
    simp only [d,norm_mul,norm_neg,Complex.norm_ofNat]
  have h₀ : (fun z ↦ E z+((Real.exp (-(m*τ)) : ℂ)-1)*b^2*dW z-2*b*db*W z) =
      fun z ↦ (E z+c*dW z)+d*W z := by funext z; dsimp only [c,d]; ring
  rw [h₀]
  have hTri := scaledCumulantNorm_add_le hR p (hE.add (hdW.const_mul c)) (hW.const_mul d)
  have hTri' := scaledCumulantNorm_add_le hR p hE (hdW.const_mul c)
  rw [scaledCumulantNorm_const_mul] at hTri'
  rw [scaledCumulantNorm_const_mul] at hTri
  refine hTri.trans ((add_le_add_right hTri' _).trans ?_)
  rw [hD]
  have hMW := scaledCumulantNorm_nonneg hR p W
  have hdMW := scaledCumulantNorm_nonneg hR p dW
  have hPos : 0 ≤ m*τ*‖b‖^2 := mul_nonneg (mul_nonneg hm hτ) (sq_nonneg _)
  have hPos' : 0 ≤ 2*‖b‖*‖db‖ := by positivity
  calc
    _ ≤ scaledCumulantNorm p R E + (m*τ*‖b‖^2)*scaledCumulantNorm p R dW +
        (2*‖b‖*‖db‖)*scaledCumulantNorm p R W :=
      add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right hC hdMW) _) _
    _ ≤ scaledCumulantNorm p R E +
        (m*τ*‖b‖^2+2*‖b‖*‖db‖)*(scaledCumulantNorm p R W+scaledCumulantNorm p R dW) := by
      nlinarith only [mul_nonneg hPos hMW,mul_nonneg hPos' hdMW]

end FixedMass
