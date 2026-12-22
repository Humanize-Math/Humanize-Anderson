import Critical.ClockTwistLine
import Mathlib.Algebra.QuadraticDiscriminant

/-! Dyadic interpolation improves a uniform fourth difference estimate to an angular error. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes MeasureTheory Set Matrix Filter
open scoped Topology
set_option maxHeartbeats 550000

variable {G : KineticMatrix} {t v d : ℝ}

namespace Twist






theorem twice (G : KineticMatrix) (t : ℝ) (m : Grid 4) :
    arg G t (m+m) = 4*arg G t m := by
  unfold arg matrixForm
  simp only [periodicFrequency,gridPoint,Pi.add_apply,Int.cast_add,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem interpolate {F : Grid 4 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hF : ∀ k, |F k| ≤ M*d^2)
    (h₄ : ∀ k m, |fourth F k m| ≤ M*arg G t m^2)
    (k m : Grid 4) (hm : 0 ≤ arg G t m) :
    |diff F k m| ≤ 32*M*d*arg G t m := by
  have he (m : Grid 4) : |diff F k m| ≤ 4*M*d^2 := by
    rw [diff,abs_le]
    constructor <;> linarith only [abs_le.mp (hF (k+m)),abs_le.mp (hF (k-m)),abs_le.mp (hF k)]
  let A (m : Grid 4) := arg G t m
  have h (n : ℕ) (m : Grid 4) (ha : 0 ≤ A m) (hu : A m ≤ d) :
      |diff F k m| ≤ 32*M*(d*A m-(A m)^2/2)+4*M*d^2*(1/4:ℝ)^n := by
    induction n generalizing m with
    | zero =>
      rw [pow_zero,mul_one]
      exact (he m).trans (le_add_of_nonneg_left (mul_nonneg (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_right hu ha,sq_nonneg (A m)])))
    | succ n ih =>
      by_cases hl : d ≤ 4*A m
      · refine (he m).trans (le_add_of_le_of_nonneg ?_ (by positivity))
        have hx := mul_le_mul_of_nonneg_left
          (show 4*d^2 ≤ 32*(d*A m-A m^2/2) by
            linarith only [mul_le_mul_of_nonneg_right hl hd,mul_le_mul_of_nonneg_right hu ha]) hM
        linarith only [hx]
      have hA : A (m+m) = 4*A m := twice G t m
      have hh := ih (m+m) (le_trans (by positivity) hA.ge) (hA.le.trans (le_of_not_ge hl))
      rw [hA] at hh
      have hx := h₄ k m
      change |diff F k (m+m)-4*diff F k m| ≤ M*A m^2 at hx
      rw [pow_succ (1/4:ℝ) n,abs_le]
      constructor <;> linarith only [abs_le.mp hh,abs_le.mp hx,mul_nonneg hM (sq_nonneg (A m))]
  rcases le_total d (A m) with hl|hl
  · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hd) hM
    change _ ≤ 32*M*d*A m
    linarith only [hh,he m,mul_nonneg hM (sq_nonneg d)]
  have he' : Tendsto (fun n : ℕ => 32*M*(d*A m-(A m)^2/2)+4*M*d^2*(1/4:ℝ)^n) atTop
      (𝓝 (32*M*(d*A m-(A m)^2/2))) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x:=32*M*(d*A m-(A m)^2/2))).add
        ((tendsto_const_nhds (x:=4*M*d^2)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)))
  have hh := ge_of_tendsto he' (Eventually.of_forall fun n => h n m hm hl)
  change _ ≤ 32*M*d*A m
  linarith only [hh,mul_nonneg hM (sq_nonneg (A m))]

end Twist
end Critical.TwoLoop.Quadrature
