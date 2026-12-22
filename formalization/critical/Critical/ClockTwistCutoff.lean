import Critical.ClockTwistInterpolate
import Mathlib.Algebra.QuadraticDiscriminant

/-! Fourth differences commute with the physical time integration in the heat leg. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist







theorem difference_integral {F : Grid 4 → ℝ → ℝ} (h : ∀ i, Continuous (F i)) (k m : Grid 4) :
    diff (fun l => ∫ q in (0:ℝ)..1, F l q) k m =
      ∫ q in (0:ℝ)..1, diff (fun l => F l q) k m := by
  rw [diff,← intervalIntegral.integral_add ((h _).intervalIntegrable _ _)
    ((h _).intervalIntegrable _ _),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (((h _).add (h _)).intervalIntegrable _ _)
      ((continuous_const.mul (h _)).intervalIntegrable _ _)]
  rfl

theorem fourth_integral {F : Grid 4 → ℝ → ℝ} (h : ∀ i, Continuous (F i)) (k m : Grid 4) :
    fourth (fun l => ∫ q in (0:ℝ)..1, F l q) k m =
      ∫ q in (0:ℝ)..1, fourth (fun l => F l q) k m := by
  have hc (m) : Continuous (fun q => diff (fun l => F l q) k m) :=
    ((h _).add (h _)).sub (continuous_const.mul (h _))
  rw [fourth,difference_integral h,difference_integral h,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _)
      ((continuous_const.mul (hc _)).intervalIntegrable _ _)]
  rfl

theorem cutoff_fourth (r : Rule G t d) {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (k m : Grid 4) :
    |fourth (fun i => cutoff (b*arg G t i)) k m| ≤ 200*arg G t m^2 := by
  let F (i : Grid 4) (q : ℝ) := gauss G t (q*b) i
  have he (i) : cutoff (b*arg G t i) = ∫ q in (0:ℝ)..1, F i q := by
    simp only [cutoff,F,gauss,neg_mul,mul_assoc]
  simp_rw [he]
  rw [fourth_integral (F:=F) (by intro i; unfold F gauss; fun_prop)]
  apply Physical.Character.interval zero_le_one le_rfl (by positivity)
  intro q hq
  exact heat_fourth r.wide r.symm r.time
    (show q*b ∈ Icc (0:ℝ) 1 from ⟨mul_nonneg hq.1.le hb.1,mul_le_one₀ hq.2 hb.1 hb.2⟩) k m

theorem kernel_difference (G : KineticMatrix) (t : ℝ) (k m l : Grid 4) :
    fourth (fun i => kernel G t i l) k m =
      gauss G t 1 l * fourth (fun i => cutoff (1*arg G t i)) (l+k) m := by
  simp only [fourth,diff,kernel,one_mul,add_assoc,add_sub_assoc]
  ring

end Twist
end Critical.TwoLoop.Quadrature
