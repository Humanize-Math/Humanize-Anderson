import Critical.TransitArcLoopQuartic

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open PAM4D FixedMass MeasureTheory Modes Filter
set_option maxHeartbeats 440000
local notation "I" => PAM4D.Grid 4
variable {A B s L : ℝ} {f : I → ℂ}

theorem frequency_twice (k : I) : frequency (k+k) = 4 * frequency k := by
  rw [frequency,frequency,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gridPoint,Pi.add_apply,Int.cast_add]
  ring

theorem angular_bound (hf : ∀ i, ‖f i‖ ≤ A) (k : I) : ‖angular f k‖ ≤ 4*A := by
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (hf _) (hf _))) (show ‖2*f 0‖ ≤ 2*A from ?_)).trans_eq ?_)
  · rw [norm_mul,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hf _) zero_le_two
  ring

theorem angular_dyadic (hf : ∀ i, ‖f i‖ ≤ A) (hb : 0 ≤ B)
    (hd : ∀ i, ‖angular f (i+i) - 4*angular f i‖ ≤ B * frequency i^2)
    (n : ℕ) (k : I) :
    ‖angular f k‖ ≤ 4*A/4^n + B * frequency k^2*(4^n-1) := by
  induction n generalizing k with
  | zero => simpa using angular_bound hf k
  | succ n ih =>
    have hu := ih (k+k)
    rw [frequency_twice] at hu
    have hc : ‖4 * angular f k‖ ≤ ‖angular f (k+k)‖ + ‖angular f (k+k)-4*angular f k‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (angular f (k+k))
        (angular f (k+k)-4*angular f k)
    rw [norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at hc
    rw [pow_succ,← div_div]
    linarith only [hu,hc,hd k,mul_nonneg hb (sq_nonneg (frequency k))]

theorem angular_interpolate (hf : ∀ i, ‖f i‖ ≤ A) (hb : 0 ≤ B)
    (hd : ∀ i, ‖angular f (i+i) - 4*angular f i‖ ≤ B * frequency i^2)
    (hl : 1 ≤ L) (k : I) :
    ‖angular f k‖ ≤ 4*A/L + B * frequency k^2*(4*L) := by
  obtain ⟨n,h₀,h₁⟩ := exists_nat_pow_near hl (by norm_num : (1:ℝ) < 4)
  have ha := (norm_nonneg _).trans (hf 0)
  have hp := zero_lt_one.trans_le hl
  refine (angular_dyadic hf hb hd (n+1) k).trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) hp h₁.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [pow_succ]
  linarith only [h₀]

end Critical.Tangent.Cubic.Warm
