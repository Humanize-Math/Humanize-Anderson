import PaperAlignment.FiniteFourierWindow
import Critical.LoopFall

/-! Momentum integrals of the positive and complementary densities. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass
open scoped Topology
set_option maxHeartbeats 420000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) (p : X) {t : ℝ}

local notation "P" => ℝ × X
variable {s : ℝ}

theorem lo_slice_int (t : ℝ) (hs : 0 < s) :
    Integrable (fun p : X => lo m (t,p) * Real.exp (-s*squareSum p)) := by
  simp only [lo,mul_assoc]
  exact (spectral_integrable m hs).const_mul t

theorem hi_slice_int (t : ℝ) (hs : 0 < s) :
    Integrable (fun p : X => hi m (t,p) * Real.exp (-s*squareSum p)) := by
  simp only [hi,mul_assoc,sub_mul,one_mul]
  exact ((gaussianProfile_integrable (n:=4) hs).sub (spectral_integrable m hs)).const_mul t

theorem lo_slice (t : ℝ) (hs : 0 < s) :
    (∫ p : X, lo m (t,p) * Real.exp (-s*squareSum p)) =
      t * (Real.pi^2/s * weight (blend m) s) := by
  simp only [lo,mul_assoc]
  rw [integral_const_mul, spectral_heat m hs]

theorem hi_slice (t : ℝ) (hs : 0 < s) :
    (∫ p : X, hi m (t,p) * Real.exp (-s*squareSum p)) =
      t * (Real.pi^2/s * (s⁻¹ - weight (blend m) s)) := by
  have he : (∫ p : X, Real.exp (-s*squareSum p)) = (Real.pi/s)^2 := by
    refine (gaussianProfile_integral 4 s).trans ?_
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
  simp only [hi,mul_assoc,sub_mul,one_mul]
  have hi : Integrable (fun p : X => Real.exp (-s*squareSum p)) := gaussianProfile_integrable hs
  have hj : Integrable (fun p : X => density m p * Real.exp (-s*squareSum p)) := spectral_integrable m hs
  rw [integral_const_mul,integral_sub hi hj,he,spectral_heat m hs]
  ring

theorem lo_inner (ht : 0 < t) :
    (∫ p : X, lo m (t,p) * Real.exp (-rad (t,p))) =
      Real.pi^2 * weight (blend m) t := by
  simp only [rad, ← neg_mul]
  rw [lo_slice m t ht]
  field_simp

theorem hi_inner (ht : 0 < t) :
    (∫ p : X, hi m (t,p) * Real.exp (-rad (t,p))) =
      Real.pi^2 * (t⁻¹ - weight (blend m) t) := by
  simp only [rad, ← neg_mul]
  rw [hi_slice m t ht]
  field_simp
  ring

theorem damped (t : ℝ) (p : X) :
    Real.exp (-rad (t,p)/4) = Real.exp (-(t/4)*squareSum p) := by
  unfold rad
  congr 1
  ring

theorem lo_slice_bound (ht : 0 < t) :
    (∫ p : X, ‖lo m (t,p) * Real.exp (-rad (t,p)/4)‖) ≤
      Real.pi^2 * (blend m).bound * (4*Real.pi)^2 * t := by
  have he (p : X) : ‖lo m (t,p) * Real.exp (-rad (t,p)/4)‖ =
      lo m (t,p) * Real.exp (-(t/4)*squareSum p) := by
    rw [damped, Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (mul_nonneg ht.le (density_nonneg m p)) (Real.exp_pos _).le
  have hs : 0 < t/4 := by positivity
  simp_rw [he]
  rw [lo_slice m t hs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (weight_upper (blend m) hs) (by positivity : 0 ≤ Real.pi^2/(t/4))) ht.le).trans_eq ?_
  field_simp
  ring

def hiConstant (m : UnitTorusMollifier) := 1 + 64 * Real.pi^2 * (blend m).radius^2
theorem hiConstant_pos : 0 < hiConstant m := by unfold hiConstant; positivity

theorem hi_slice_bound (ht : 0 < t) :
    (∫ p : X, ‖hi m (t,p) * Real.exp (-rad (t,p)/4)‖) ≤
      hiConstant m * t^(-2:ℝ) := by
  have he (p : X) : ‖hi m (t,p) * Real.exp (-rad (t,p)/4)‖ =
      hi m (t,p) * Real.exp (-(t/4)*squareSum p) := by
    rw [damped,Real.norm_eq_abs,abs_of_nonneg]
    exact mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr (density_le_one m p))) (Real.exp_pos _).le
  have hs : 0 < t/4 := by positivity
  simp_rw [he]
  rw [hi_slice m t hs,Real.rpow_neg ht.le,Real.rpow_two]
  have hw := fall_weight (blend m) hs
  rw [abs_sub_comm] at hw
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hw) (by positivity : 0 ≤ Real.pi^2/(t/4))) ht.le).trans ?_
  unfold hiConstant
  rw [add_mul]
  refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
  field_simp
  ring

end Critical.TwoLoop.Return.FinitePart
end

