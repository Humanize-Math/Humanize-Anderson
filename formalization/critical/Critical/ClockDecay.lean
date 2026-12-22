import Critical.ClockIntegral

/-!
# From the two component remainder bounds to the clock estimate

In logarithmic time the boundary terms are measured relative to the
outer ends of the run. The two-loop bulk remainder is of order B^(5/4),
whereas the derivative of the logarithmic correction costs order B².
-/

noncomputable section
namespace Critical.TwoLoop.Run
open Set

/-- Common error profile before converting the two ODE residuals into
the derivative of the reciprocal variable. -/
def profile (r : Run) (H L R ω b t : ℝ) : ℝ :=
  H*b^(5/4:ℝ) + L*Real.exp (-ω*(t-r.time 0)) + R*Real.exp (-ω*(r.time r.n-t))

/-- The measured variance is bounded by M/N. The small parameter a
controls both integrated boundary errors and the two bulk terms. -/
structure Envelope (r : Run) (K N a : ℝ) where
  ω : ℝ
  L : ℝ
  R : ℝ
  J : ℝ
  M : ℝ
  H : ℝ
  positive : 0 < ω
  left : 0 ≤ L
  right : 0 ≤ R
  nonneg : 0 ≤ H
  length : r.time r.n-r.time 0 ≤ 4*N
  smallLeft : L/ω ≤ K*a
  smallRight : R/ω ≤ K*a
  smallJump : J ≤ K*a
  jumps : (∑ j ∈ Finset.range r.n, r.jump j) ≤ J
  variance : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d, (r.p j).B t ≤ M/N
  quadratic : ∀ j < r.n, 3*((r.p j).C*(M/N))^2 ≤ K*a/N/2
  power : H*(M/N)^(5/4:ℝ) ≤ K*a/N/2
  varError : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d,
    |(r.p j).E t| ≤ 4*(r.p j).i * r.profile H L R ω ((r.p j).B t) t
  kinError : ∀ j < r.n, ∀ t ∈ Icc (r.p j).a (r.p j).d,
    |(r.p j).F t| ≤ 2*(r.p j).i * r.profile H L R ω ((r.p j).B t) t

namespace Envelope

private theorem combine {i e f k : ℝ} (hi : 0 < i)
    (he : |e| ≤ 4*i*k) (hf : |f| ≤ 2*i*k) : |betaError i e f| ≤ k := by
  have hp : 0 < 8*i := by positivity
  rw [betaError,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [he,hf]

variable {r : Run} {K N a : ℝ} (h : r.Envelope K N a)

/-- The normalized error (2F−E)/(8i) is controlled without requiring
any sign cancellation between the two unknown remainders. -/
theorem decay : r.Decay (K*a/N) h.L h.R h.ω h.J := by
  refine ⟨h.left,h.right,h.positive,?_,h.jumps⟩
  intro j hj t ht
  have hb := ((r.p j).variance t ht).le
  have hc : 0 ≤ (r.p j).C :=
    (mul_nonneg (by norm_num) (r.p j).positive.le).trans (r.p j).bound
  have hv := h.variance j hj t ht
  have hq := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hc hb) (mul_le_mul_of_nonneg_left hv hc) 2)
    (show (0:ℝ) ≤ 3 by norm_num)).trans (h.quadratic j hj)
  have he := combine (r.p j).positive (h.varError j hj t ht) (h.kinError j hj t ht)
  have hp := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb hv (show (0:ℝ) ≤ 5/4 by norm_num)) h.nonneg).trans h.power
  unfold profile at he
  linarith only [hq,he,hp]

include h in
/-- Four units for the bulk, one for each boundary and one for the jumps. -/
theorem estimate (hK : 1 ≤ K) (hN : 0 < N) (ha : 0 < a) : r.total ≤ 7*K*a := by
  have hk := zero_lt_one.trans_le hK
  have hbulk : (r.time r.n-r.time 0)*(K*a/N) ≤ 4*K*a := by
    refine (mul_le_mul_of_nonneg_right h.length (show 0 ≤ K*a/N by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  refine h.decay.total.trans ?_
  rw [add_div]
  linarith only [h.smallJump,hbulk,h.smallLeft,h.smallRight]

end Envelope
end Critical.TwoLoop.Run

