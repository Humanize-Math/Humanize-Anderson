import Critical.AnnulusPowerTaylor

/-! Convexity estimates for all even spatial powers d=2(n+2). -/
noncomputable section
namespace Critical.Shield.Spatial.Quartic.Moment
open scoped ComplexConjugate
set_option maxHeartbeats 590000

abbrev order (n : ℕ) := 2*(n+2)
theorem order_pos (n : ℕ) : 0 < order n := by unfold order; omega
theorem order_even (n : ℕ) : Even (order n) := ⟨n+2, two_mul _⟩

def remainder (n : ℕ) (x y : ℂ) :=
  ‖x‖^order n - ‖y‖^order n - (2*(n+2:ℝ))*‖y‖^(2*(n+1))*((x-y)*conj y).re

private def sumQ (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a * sumQ a b n + (n+2:ℝ) * b^(n+1)

private theorem sumQ_expand (a b : ℝ) (n : ℕ) :
    a^(n+2) - b^(n+2) - (n+2:ℝ)*b^(n+1)*(a-b) = (a-b)^2 * sumQ a b n := by
  induction n with
  | zero => simp [sumQ]; ring
  | succ n ih =>
    rw [sumQ]
    push_cast
    linear_combination a * ih

private theorem remainder_expand (n : ℕ) (x y : ℂ) :
    remainder n x y = (‖x‖^2-‖y‖^2)^2*sumQ (‖x‖^2) (‖y‖^2) n +
      (n+2:ℝ)*(‖y‖^2)^(n+1)*‖x-y‖^2 := by
  have hh := Complex.normSq_add (x-y) y
  simp only [sub_add_cancel,Complex.normSq_eq_norm_sq] at hh
  unfold remainder order
  rw [← sumQ_expand, pow_mul,pow_mul,pow_mul]
  linear_combination (n+2:ℝ)*(‖y‖^2)^(n+1)*hh

private theorem sumQ_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a^n ≤ sumQ a b n := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih =>
    rw [sumQ,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih ha).trans (le_add_of_nonneg_right (by positivity))

private theorem sumQ_upper {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ c) (h₂ : b ≤ c) (n : ℕ) :
    sumQ a b n ≤ (n+2:ℝ)^2 * c^n := by
  have hc := ha.trans h₁
  induction n with
  | zero => simp [sumQ]
  | succ n ih =>
    rw [sumQ]
    have hn := (pow_nonneg ha n).trans (sumQ_lower ha hb n)
    calc
      _ ≤ c * ((n+2:ℝ)^2 * c^n) + (n+2:ℝ) * c^(n+1) := by gcongr
      _ = ((n+2:ℝ)^2 + (n+2:ℝ)) * c^(n+1) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast
        linarith only [Nat.cast_nonneg (α:=ℝ) n]

def lower (n : ℕ) : ℝ := 6^(n+1)+4*3^(n+2)
def upper (n : ℕ) : ℝ := 4*(n+2:ℝ)^2+(n+2:ℝ)
theorem lower_pos (n : ℕ) : 0 < lower n := by unfold lower; positivity
theorem upper_pos (n : ℕ) : 0 < upper n := by unfold upper; positivity

theorem remainder_lower (n : ℕ) (x y : ℂ) :
    ‖x-y‖^order n ≤ lower n*remainder n x y := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
  have hd : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
    linarith only [he,sq_nonneg (‖x‖-‖y‖)]
  have hu := mul_le_mul_of_nonneg_left (sumQ_lower (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) n)
    (sq_nonneg (‖x‖^2-‖y‖^2))
  have hs := (show 0 ≤ (‖x‖^2-‖y‖^2)^2*(‖x‖^2)^n by positivity).trans hu
  rw [remainder_expand,order,pow_mul,lower]
  rcases le_total (‖x‖^2) (2*‖y‖^2) with h | h
  · have hl := pow_le_pow_left₀ (sq_nonneg ‖x-y‖)
      (by linarith only [hd,h] : ‖x-y‖^2 ≤ 6*‖y‖^2) (n+1)
    rw [mul_pow] at hl
    have hh : (1:ℝ) ≤ (n+2:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
    calc
      _ ≤ 6^(n+1)*(‖y‖^2)^(n+1)*‖x-y‖^2 := by
        rw [pow_succ _ (n+1)]
        exact mul_le_mul_of_nonneg_right hl (by positivity)
      _ = 6^(n+1)*(1*(‖y‖^2)^(n+1)*‖x-y‖^2) := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right (by positivity))
        ((show 1*(‖y‖^2)^(n+1)*‖x-y‖^2 ≤ (n+2:ℝ)*(‖y‖^2)^(n+1)*‖x-y‖^2 by gcongr).trans
          (le_add_of_nonneg_left hs)) (by positivity) (by positivity)
  have hl := pow_le_pow_left₀ (sq_nonneg ‖x-y‖)
    (by linarith only [hd,h] : ‖x-y‖^2 ≤ 3*‖x‖^2) (n+2)
  have hv := pow_le_pow_left₀ (sq_nonneg ‖x‖)
    (by linarith only [h] : ‖x‖^2 ≤ 2*(‖x‖^2-‖y‖^2)) 2
  have hg := mul_le_mul_of_nonneg_right hv (show 0 ≤ (‖x‖^2)^n by positivity)
  rw [mul_pow] at hl
  refine hl.trans ?_
  calc
    _ ≤ 3^(n+2)*((2*(‖x‖^2-‖y‖^2))^2*(‖x‖^2)^n) := by
      rw [pow_add (‖x‖^2) n 2,mul_comm ((‖x‖^2)^n)]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 4*3^(n+2)*((‖x‖^2-‖y‖^2)^2*(‖x‖^2)^n) := by ring
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
      (hu.trans (le_add_of_nonneg_right (by positivity))) (by positivity) (by positivity)

theorem remainder_upper (n : ℕ) (x y : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε^(n+1)*remainder n x y ≤
      (upper n * ε^(n+2))*(‖x‖^order n + ‖y‖^order n) + upper n * ‖x-y‖^order n := by
  let c := max (‖x‖^2) (‖y‖^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hx : ‖x‖^2 ≤ c := le_max_left _ _
  have hy : ‖y‖^2 ≤ c := le_max_right _ _
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) 2
  rw [sq_abs] at h₁
  have h₂ : (‖x‖+‖y‖)^2 ≤ 4*c := by
    linarith only [sq_nonneg (‖x‖-‖y‖),hx,hy]
  have h₃ : (‖x‖^2-‖y‖^2)^2 ≤ ‖x-y‖^2*(4*c) := by
    rw [sq_sub_sq, mul_pow, mul_comm]
    exact mul_le_mul h₁ h₂ (sq_nonneg _) (by positivity)
  have h₄ := sumQ_upper (sq_nonneg _) (sq_nonneg _) hx hy n
  have hu : remainder n x y ≤ upper n*c^(n+1)*‖x-y‖^2 := by
    rw [remainder_expand]
    calc
      _ ≤ (‖x-y‖^2*(4*c))*((n+2:ℝ)^2*c^n) + (n+2:ℝ)*c^(n+1)*‖x-y‖^2 := by
        have hn := (show 0 ≤ (‖x‖^2)^n by positivity).trans
          (sumQ_lower (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) n)
        gcongr
      _ = _ := by unfold upper; ring
  have hp := upper_pos n
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg hε (n+1))).trans ?_
  rcases le_total (‖x-y‖^2) (ε*c) with h | h
  · have hh : c^(n+2) ≤ ‖x‖^order n+‖y‖^order n := by
      unfold c order
      rw [pow_mul,pow_mul]
      rcases le_total (‖x‖^2) (‖y‖^2) with h' | h'
      · rw [max_eq_right h']
        exact le_add_of_nonneg_left (by positivity)
      rw [max_eq_left h']
      exact le_add_of_nonneg_right (by positivity)
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ ε^(n+1)*(upper n*c^(n+1)*(ε*c)) := by gcongr
      _ = (upper n*ε^(n+2))*c^(n+2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  have h' := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ ε*c by positivity) h (n+1)) (sq_nonneg ‖x-y‖)
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [order,pow_mul,pow_succ _ (n+1)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h' hp.le)
  rw [mul_pow]
  ring

@[fun_prop] theorem continuous_remainder (n : ℕ) {X : Type*} [TopologicalSpace X] {u v : X → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x => remainder n (u x) (v x)) := by
  unfold remainder
  have hw : Continuous (fun x => conj (v x)) := continuous_star.comp hv
  fun_prop

end Critical.Shield.Spatial.Quartic.Moment
