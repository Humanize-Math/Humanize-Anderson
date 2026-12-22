import PaperAlignment.ShapeTrace

/-! The derivative of the autocorrelation has total variation at most
four for every point of the convex mollifier segment. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set Metric PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate Matrix
set_option maxHeartbeats 850000
local notation "X" => Coordinates 4
variable (m n : UnitTorusMollifier) {t : ℝ} {Q : Entries} {f : X → ℝ} {B : ℝ}

theorem direction_total (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ x, |direction m n t ht x|) ≤ 4 := by
  let a := segment m n t ht
  let g (x : X) := |drift m n x|
  have hg : Integrable g := (drift_zero m n).1.abs
  have hh : (∫ x, g x) ≤ 2 := by
    have hu := (density_int n).add (density_int m)
    refine (integral_mono hg hu fun x => ?_).trans_eq ?_
    · change |n.φ x - m.φ x| ≤ n.φ x + m.φ x
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (m.nonneg x),abs_of_nonneg (n.nonneg x)])
    simp only [Pi.add_apply]
    rw [integral_add (density_int n) (density_int m),n.mass,m.mass]
    norm_num
  have hi := ((density_int a).integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg).const_mul (2:ℝ)
  refine (integral_mono (direction_zero m n ht).1.abs hi (fun x => ?_)).trans ?_
  · rw [direction,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [convolution_mul,convolution_mul]
    refine abs_integral_le_integral_abs.trans_eq ?_
    apply integral_congr_ae
    filter_upwards with y
    rw [abs_mul,abs_of_nonneg (a.nonneg y)]
  rw [integral_const_mul,integral_convolution _ (density_int a) hg,a.mass]
  change 2*(1*(∫ x, g x)) ≤ _
  linarith only [hh]

theorem angle_moment_bound (hQ : Q ∈ interior) (ht : t ∈ Icc (0:ℝ) 1)
    (i j : Fin 4) : |moment Q (direction m n t ht) i j| ≤ 8 := by
  let f := direction m n t ht
  have hi : Integrable f := (direction_zero m n ht).1
  have ha := ratio_int hi hQ i j
  refine abs_integral_le_integral_abs.trans ((integral_mono ha.abs
    (hi.abs.const_mul 2) (fun x => ?_)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (ratio_le hQ i j x) (abs_nonneg _)
  rw [integral_const_mul]
  have hh : (∫ x, |f x|) ≤ 4 := direction_total m n ht
  linarith only [hh]

end Critical.TwoLoop.Return.FinitePart
end