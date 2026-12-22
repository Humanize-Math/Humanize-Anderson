import PaperAlignment.ShapeTrace
import PaperAlignment.ShapeBubbleSlope
import Critical.LoopFactor

/-! Uniform size of the anisotropic term and its cost on changing
the physical matrix.  No componentwise vanishing is used. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart.Mixing
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff
set_option maxHeartbeats 480000
variable (m n : UnitTorusMollifier) {t a b : ℝ} {Q : Entries}

open Difference
local notation "X" => Coordinates 4

theorem direction_bound (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, |direction m n t ht x|) ≤ 4 := by
  let f := segment m n t ht
  let g := fun x => |drift m n x|
  have hg : Integrable g := (drift_zero m n).1.abs
  have hh : (∫ x, g x) ≤ 2 := by
    refine (integral_mono hg ((density_int n).add (density_int m)) (fun x => ?_)).trans ?_
    · change |n.φ x - m.φ x| ≤ n.φ x + m.φ x
      simpa only [abs_of_nonneg (m.nonneg x),abs_of_nonneg (n.nonneg x)] using
        abs_sub (n.φ x) (m.φ x)
    · simp only [Pi.add_apply]
      rw [integral_add (density_int n) (density_int m),n.mass,m.mass]
      norm_num
  have hp (x : X) : |direction m n t ht x| ≤
      2 * convolution f.φ g (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    rw [direction,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),convolution_mul,convolution_mul]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (.of_forall fun y => by
      change ‖f.φ y * drift m n (x-y)‖ = f.φ y * g (x-y)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (f.nonneg y)])
  refine (integral_mono (direction_zero m n ht).1.abs
    (((density_int f).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg).const_mul 2)
    hp).trans ?_
  rw [integral_const_mul,integral_convolution _ (density_int f) hg,f.mass]
  simp only [ContinuousLinearMap.mul_apply',one_mul]
  linarith

theorem angular_bound (ht : t ∈ Icc (0:ℝ) 1) (hQ : Q ∈ interior) (i j : Fin 4) :
    |angular m n ht Q i j| ≤ 8 := by
  have hz : |moment Q (direction m n t ht) i j| ≤ 8 := by
    rw [moment,Matrix.of_apply,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (ratio_int (direction_zero m n ht).1 hQ i j).norm
      ((direction_zero m n ht).1.abs.const_mul 2) (fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (ratio_le hQ i j x) (abs_nonneg _)
    · rw [integral_const_mul]
      linarith only [direction_bound m n ht]
  have hd : 1/2 ≤ Real.sqrt (tensor Q).det := by
    linarith only [abs_le.mp (det_control (by norm_num) le_rfl (tensor_cube hQ))]
  have hh : 1 ≤ 8*Real.pi^2 * Real.sqrt (tensor Q).det :=
    le_trans (by nlinarith only [Real.two_le_pi] : (1:ℝ) ≤ 8*Real.pi^2 * (1/2))
      (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [angular,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg
    (inv_nonneg.mpr (zero_le_one.trans hh))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hh)).trans hz

end Critical.TwoLoop.Return.FinitePart.Mixing
end
