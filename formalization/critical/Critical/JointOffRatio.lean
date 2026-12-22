import Critical.SeedMesh

/-! Scale comparisons for the spatial recursion in T:locrec.
A polynomial loss in the ratio of two radii is absorbed by the
strict margin between successive radii after removing a collar. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open Filter Seed
open scoped Topology
set_option maxHeartbeats 600000

variable {a θ c ε x r : ℝ} {w : ℕ → ℝ} {n : ℕ}

theorem absorb (ha : 1 < a) (hc : 0 < c) (hθ : 1 < θ*a) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {x r : ℝ}, T ≤ x → a ≤ r →
      r^2 * Real.exp (-(c*(θ*r*x))) ≤ ε * (r⁻¹)^2 * Real.exp (-(c*x)) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  let d := θ - 1/a
  have hd : 0 < d := sub_pos.mpr ((div_lt_iff₀ ha₀).mpr hθ)
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) (c*d) (mul_pos hc hd)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually (ge_mem_nhds he))
  refine ⟨max 1 T,le_max_left _ _,?_⟩
  intro x r hx hr
  have hx₀ : 1 ≤ x := (le_max_left _ _).trans hx
  have hx' := zero_lt_one.trans_le hx₀
  have hr' := ha₀.trans_le hr
  have he₁ : T ≤ r*x := ((le_max_right _ _).trans hx).trans
    (le_mul_of_one_le_left hx'.le (ha.le.trans hr))
  have hi := hT _ he₁
  rw [Real.rpow_natCast] at hi
  have hu : d*r ≤ θ*r-1 := by
    have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1/a)
    rw [one_div,mul_inv_cancel₀ ha₀.ne',mul_comm r] at hh
    unfold d
    rw [sub_mul,one_div]
    exact sub_le_sub_left hh _
  have hb : r^4*Real.exp (-(c*(θ*r*x)) + c*x) ≤ ε := by
    refine le_trans (mul_le_mul (pow_le_pow_left₀ hr'.le
      (le_mul_of_one_le_right hr'.le hx₀) 4) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (by positivity)) hi
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos hc hx').le]
  have hs := mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ (r⁻¹)^2 * Real.exp (-(c*x)))
  refine (le_of_eq ?_).trans (hs.trans_eq (by ring))
  rw [mul_mul_mul_comm,← Real.exp_add,add_neg_cancel_right]
  field_simp
  ring

structure Geometric (w : ℕ → ℝ) (n : ℕ) (a : ℝ) : Prop where
  large : 1 < a
  pos : ∀ i, 0 < w i
  step : ∀ i, i+1 < n → a*w i ≤ w (i+1)

namespace Geometric
variable (h : Geometric w n a)
include h

theorem before {i j : ℕ} (hj : j < n) (hi : i < j) : a ≤ w j / w i := by
  rw [le_div_iff₀ (h.pos i)]
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
    · subst i; exact h.step j hj
    have hu := ih (by omega) (by omega)
    exact hu.trans ((le_mul_of_one_le_left (h.pos j).le h.large.le).trans (h.step j hj))

theorem square_sum {j : ℕ} (hj : j < n) :
    (a^2-1)*(∑ i ∈ Finset.range j, (w i/w j)^2) ≤ 1 := by
  have hc : 0 < a := zero_lt_one.trans h.large
  have ht : (a^2-1)*(∑ i ∈ Finset.range j, w i ^ 2) ≤ w j ^ 2 := by
    induction j with
    | zero => simp [sq_nonneg]
    | succ j ih =>
      have hw := h.pos j
      have hh := pow_le_pow_left₀ (mul_pos hc hw).le (h.step j hj) 2
      rw [Finset.sum_range_succ]
      nlinarith only [ih (by omega),hh]
  simp_rw [div_pow,← Finset.sum_div,← mul_div_assoc]
  exact (div_le_one (sq_pos_of_pos (h.pos j))).mpr ht

omit h in
theorem comparison (ha : 1 < a) (hc : 0 < c) (hθ : 1 < θ*a) (he : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {w : ℕ → ℝ} {n : ℕ}, Geometric w n a → ∀ {R : ℝ} {j : ℕ}, j < n → T ≤ R/w j →
    ∀ i < j, (w j/w i)^2 * Real.exp (-(c*(θ*R/w i))) ≤
      ε * (w i/w j)^2 * Real.exp (-(c*(R/w j))) := by
  obtain ⟨T,hT,ht⟩ := absorb ha hc hθ he
  refine ⟨T,hT,?_⟩
  intro w n h R j hj hR i hi
  have hh := ht hR (h.before hj hi)
  rw [inv_div,show θ*(w j/w i)*(R/w j) = θ*R/w i by
    have := h.pos i; have := h.pos j
    field_simp ; ring] at hh
  exact hh

end Geometric
end Critical.Shield.Alarm.OffBall.Collar


