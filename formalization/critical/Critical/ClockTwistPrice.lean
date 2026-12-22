import Critical.ClockTwistCutoff
import Mathlib.Algebra.QuadraticDiscriminant

/-! Stable angular quadrature for the shifted heat leg. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist








theorem difference_sum {F : Grid 4 → Grid 4 → ℝ} (h : ∀ i, Summable (F i)) (k m : Grid 4) :
    HasSum (fun l => diff (fun i => F i l) k m) (diff (fun i => ∑' l, F i l) k m) :=
  ((h (k+m)).hasSum.add (h (k-m)).hasSum).sub ((h k).hasSum.mul_left 2)

theorem fourth_sum {F : Grid 4 → Grid 4 → ℝ} (h : ∀ i, Summable (F i)) (k m : Grid 4) :
    HasSum (fun l => fourth (fun i => F i l) k m) (fourth (fun i => ∑' l, F i l) k m) :=
  (difference_sum h k (m+m)).sub ((difference_sum h k m).mul_left 4)

theorem lattice_bound (r : Rule G t d) : wt G t * ∑' l, gauss G t 1 l ≤ 17 := by
  linarith only [κ_le,r.small,abs_le.mp r.ordinary.error]

theorem uniform_fourth (r : Rule G t d) (k m : Grid 4) :
    |fourth (residue G t) k m| ≤ 5000*arg G t m^2 := by
  let F (i) := ∑' l, kernel G t i l
  let J (i) := cutoff ((1/2)*arg G t i)
  have he : fourth (residue G t) k m = wt G t * fourth F k m - κ/2 * fourth J k m := by
    simp only [fourth,diff,residue,F,J,one_div,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹]
    ring
  have hh := fourth_sum (F:=kernel G t) (fun i => (integrated r i).summable) k m
  have hw : 0 < wt G t := mul_pos (sq_pos_of_pos r.time) r.positive
  have hb : |fourth F k m| ≤ (∑' l, gauss G t 1 l)*(200*arg G t m^2) := by
    rw [show fourth F k m = _ from hh.tsum_eq.symm,← tsum_mul_right,← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hh.summable.norm).trans (hh.summable.norm.tsum_le_tsum ?_ (r.ordinary.summable.mul_right _))
    intro l
    rw [kernel_difference,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < gauss G t 1 l from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (cutoff_fourth r ⟨zero_le_one,le_rfl⟩ _ _) (Real.exp_pos _).le
  have hc : |fourth J k m| ≤ 200*arg G t m^2 := cutoff_fourth r (by norm_num : (1/2:ℝ) ∈ Icc 0 1) k m
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul (κ/2),abs_of_pos hw,abs_of_pos (half_pos κ_pos)]
  have he' := mul_le_mul_of_nonneg_left hb hw.le
  have hh' := mul_le_mul_of_nonneg_right (lattice_bound r) (sq_nonneg (arg G t m))
  linarith only [he',hh',mul_le_mul_of_nonneg_left hc (half_pos κ_pos).le,
    mul_le_mul_of_nonneg_right κ_le (sq_nonneg (arg G t m)),sq_nonneg (arg G t m)]

theorem angular (r : Rule G t d) (k m : Grid 4) :
    |diff (residue G t) k m| ≤ 160000*d*arg G t m := by
  have hh (i : Grid 4) : |residue G t i| ≤ 5000*d^2 :=
    (integrated r i).error.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  exact (interpolate (by norm_num) r.step.le hh (uniform_fourth r) k m (arg_nonneg r.wide r.time m)).trans_eq (by ring)

end Twist
end Critical.TwoLoop.Quadrature
