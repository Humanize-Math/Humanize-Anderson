import Critical.TangentBoundary

/-! The three scalar endpoint readings need not annihilate the six mixed
finite differences of the tensor problem. Allow a final kinetic error
bounded by the measured fourth remainder times the coupling. -/
noncomputable section
namespace Critical.Tangent
open Finset
set_option maxHeartbeats 850000

structure AxisEnd (p : Budget) (s : Series) : Prop where
  m : s.m p.J = 0
  z : |s.z p.J| ≤ p.g * s.F p.J
  v : s.v p.J = 0

theorem Budget.backward_le (p : Budget) (f : ℕ → ℝ) {K : ℝ} (hk : 0 ≤ K) (hend : f p.J ≤ 2*K*p.W p.J)
    (h : ∀ i < p.J, f i ≤ f (i+1) + K*p.W i) :
    ∀ i ≤ p.J, f i ≤ 2*K*p.W i := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    exact hend
  | of_succ i hi ih =>
    linarith only [h i hi,ih,mul_le_mul_of_nonneg_left (p.shrink i hi) hk]

namespace Blocks
variable {p : Budget} {s : Series} {L μ t u : ℝ} (h : Blocks p s L μ t u)
  (z : AxisEnd p s)
include h z

theorem axis_mz_bound (i : ℕ) (hi : i ≤ p.J) :
    |s.m i| + |s.z i| ≤ 4*p.A*p.g*height p s L μ t u*p.W i := by
  have hk := mul_nonneg (mul_pos p.positive p.coupling).le h.positive
  have hh := p.backward_le (fun j => |s.m j|+|s.z j|)
    (show 0 ≤ 2*(p.A*p.g*height p s L μ t u) by positivity)
    (by
      simp only [z.m,abs_zero,zero_add]
      refine z.z.trans ((mul_le_mul_of_nonneg_left (h.f_bound p.J le_rfl) p.coupling.le).trans ?_)
      have ht := (le_add_of_nonneg_left h.input).trans h.input_bound
      have he := (mul_le_mul_of_nonneg_left ht p.initial).trans
        (mul_le_mul_of_nonneg_right p.eps h.positive)
      have ha := mul_le_mul_of_nonneg_right p.unit h.positive
      have hu := mul_le_mul_of_nonneg_right p.large h.positive
      have hb : 2*p.A*p.g*height p s L μ t u + p.ε*expense μ t u ≤
          4*p.A*height p s L μ t u := by linarith only [he,ha,hu,h.positive]
      have hq := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb (p.weight p.J le_rfl).le) p.coupling.le
      exact hq.trans_eq (by ring)) (by
      intro j hj
      have hb := h.back j hj
      have he := mul_le_of_le_one_left (abs_nonneg (s.m (j+1))) (p.scale j hj).2
      have hw := mul_le_mul_of_nonneg_right p.enlarge
        (mul_nonneg p.coupling.le (mul_nonneg (p.weight j hj.le).le h.positive))
      dsimp only
      linarith only [hb.1,hb.2,he,hw]) i hi
  exact hh.trans_eq (by ring)

end Blocks
end Critical.Tangent
