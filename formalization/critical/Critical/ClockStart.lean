import Critical.Endpoint

/-!
§9. Cost of replacing the determinant clock at the lower end by the
physical coupling. The auxiliary lower bound on both arguments of log
is chosen here from the first measurement.
-/
noncomputable section
namespace Critical.TwoLoop.Endpoint
set_option maxHeartbeats 600000

variable (p : Endpoint) {K a : ℝ}

def charge (K : ℝ) := 8*K + 5*K^2 + 4*K^3

theorem charge_ge (hK : 1 ≤ K) : K ≤ charge K := by
  have : 0 < K := zero_lt_one.trans_le hK
  unfold charge
  linarith only [hK,sq_nonneg K,pow_pos this 3]

structure Start (K a : ℝ) : Prop where
  upper : p.D ≤ K
  inv : 1/p.D ≤ K
  square : p.q*(1+p.U^2) ≤ K*a
  small : 1/2 ≤ 1+p.q*p.U
  error : |p.e| ≤ K*a
  det : |p.run.value 0 - (1/(p.D*p.b₀)+1/8)| ≤ K*a

namespace Start
variable {p}

theorem linear (h : p.Start K a) : p.q*|p.U| ≤ K*a := by
  have hu : |p.U| ≤ 1+p.U^2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p.U-1),sq_nonneg (p.U+1)]
  exact (mul_le_mul_of_nonneg_left hu p.hq.le).trans h.square

private theorem den (h : p.Start K a) : 1/(p.D*(1+p.q*p.U)) ≤ 2*K := by
  have hh := p.hD
  calc
    _ ≤ 1/(p.D*(1/2)) := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h.small hh.le)
    _ = 2*(1/p.D) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.inv (by norm_num)

private theorem quadratic (h : p.Start K a) :
    |p.q*p.U^2/(p.D*(1+p.q*p.U)) - p.e/p.D| ≤ 3*K^2*a := by
  have hd := p.hD
  have hq := p.hq
  have hs := p.hsmall
  have hi : p.q*p.U^2 ≤ K*a := by linarith only [h.square,hq]
  calc
    _ ≤ |p.q*p.U^2/(p.D*(1+p.q*p.U))| + |p.e/p.D| := abs_sub _ _
    _ = p.q*p.U^2*(1/(p.D*(1+p.q*p.U))) + |p.e| * (1/p.D) := by
      rw [abs_of_nonneg (show 0 ≤ p.q*p.U^2/(p.D*(1+p.q*p.U)) by positivity),
        abs_div,abs_of_pos hd,mul_one_div,mul_one_div]
    _ ≤ K*a*(2*K)+K*a*K := add_le_add
      (mul_le_mul hi h.den (by positivity) ((by positivity : 0 ≤ p.q*p.U^2).trans hi))
      (mul_le_mul h.error h.inv (by positivity) ((abs_nonneg _).trans h.error))
    _ = _ := by ring

private theorem low_pos (p : Endpoint) : 0 < p.b₀ := by
  rw [p.hlow,show p.q+p.q^2*p.U = p.q*(1+p.q*p.U) by ring]
  exact mul_pos p.hq p.hsmall

private theorem below (h : p.Start K a) (hs : K*a ≤ 1/8) :
    1/(2*K*p.q) ≤ p.run.value 0 ∧ 1/(2*K*p.q) ≤ 1/(p.D*p.q) := by
  have hK := p.hD.trans_le h.upper
  have hp := p.hq
  have hb : p.b₀ ≤ 2*p.q := by
    have hu := (mul_le_mul_of_nonneg_left (le_abs_self p.U) hp.le).trans (h.linear.trans hs)
    rw [p.hlow]
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,hp]
  have hd : p.D*p.b₀ ≤ 2*K*p.q :=
    (mul_le_mul h.upper hb (low_pos p).le hK.le).trans_eq (by ring)
  refine ⟨?_,one_div_le_one_div_of_le (mul_pos p.hD hp)
    (mul_le_mul_of_nonneg_right (by linarith only [h.upper,hK]) hp.le)⟩
  apply (one_div_le_one_div_of_le (mul_pos p.hD (low_pos p)) hd).trans
  linarith only [(abs_le.mp (h.det.trans hs)).1]

private theorem log_gap (h : p.Start K a) (hs : K*a ≤ 1/8) :
    |p.run.value 0 - 1/(p.D*p.q)| / (1/(2*K*p.q)) ≤ (2*K^2+4*K^3)*a := by
  have hK := p.hD.trans_le h.upper
  have hp := p.hq
  have hd := p.hD
  have hu := p.hsmall
  have he : 1/(p.D*p.b₀) - 1/(p.D*p.q) = -p.U/(p.D*(1+p.q*p.U)) := by
    rw [p.hlow,show p.q+p.q^2*p.U = p.q*(1+p.q*p.U) by ring]
    field_simp
    ring
  have hc : |p.run.value 0 - 1/(p.D*p.b₀)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (h.det.trans hs)]
  have hw : |p.run.value 0 - 1/(p.D*p.q)| ≤ 1 + |p.U| * (2*K) := by
    refine (abs_sub_le _ (1/(p.D*p.b₀)) _).trans (add_le_add hc ?_)
    rw [he,abs_div,abs_neg,abs_of_pos (mul_pos hd hu),← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.den (abs_nonneg _)
  have hq : p.q ≤ K*a := by
    linarith only [h.square,mul_nonneg hp.le (sq_nonneg p.U)]
  calc
    _ = 2*K*(p.q*|p.run.value 0 - 1/(p.D*p.q)|) := by rw [one_div (2*K*p.q),div_inv_eq_mul]; ring
    _ ≤ 2*K*(p.q*(1+|p.U| * (2*K))) := by gcongr
    _ = 2*K*(p.q+p.q*|p.U| * (2*K)) := by ring
    _ ≤ 2*K*(K*a+K*a*(2*K)) :=
      mul_le_mul_of_nonneg_left (add_le_add hq
        (mul_le_mul_of_nonneg_right h.linear (by positivity))) (by positivity)
    _ = _ := by ring

/-- Only the auxiliary parameter r is changed. All physical measurements
and the entire run are preserved, including the final radius. -/
theorem price (h : p.Start K a) (hs : K*a ≤ 1/8) (ht : p.run.total ≤ 7*K*a) :
    ∃ z : Endpoint, z.run = p.run ∧ z.D = p.D ∧ z.A = p.A ∧ z.L = p.L ∧ z.q = p.q ∧
      z.penalty ≤ charge K*a := by
  have hK := p.hD.trans_le h.upper
  have hp := p.hq
  obtain ⟨hl,hr⟩ := h.below hs
  let z : Endpoint := {p with r := 1/(2*K*p.q), hr := by positivity, hra := hl, hry := hr}
  refine ⟨z,rfl,rfl,rfl,rfl,rfl,?_⟩
  have hn : 0 ≤ |p.run.value 0 - 1/(p.D*p.q)| / (1/(2*K*p.q)) := by positivity
  simp only [penalty,z,charge]
  linarith only [ht,h.det,h.quadratic,h.log_gap hs,hn]

end Start
end Critical.TwoLoop.Endpoint
