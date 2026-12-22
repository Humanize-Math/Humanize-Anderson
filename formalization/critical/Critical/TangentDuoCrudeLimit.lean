import Critical.TangentFlatGrid

noncomputable section
namespace Critical
open Filter Topology
set_option maxHeartbeats 420000
variable {A N σ u β : ℝ} {k : ℕ}

/-- Common threshold for the two grids. The second branch spends the
polynomial loss of the exceptional-set estimate before normalizing. -/
def readingLimit (A : ℝ) : ℝ :=
  max (Real.exp A) (Real.exp (2*A)/(4*A^260))

theorem readingLimit_ge (A : ℝ) : Real.exp A ≤ readingLimit A := le_max_left _ _

theorem readingLimit_pos (A : ℝ) : 0 < readingLimit A :=
  (Real.exp_pos A).trans_le (readingLimit_ge A)

theorem readingLimit_clip (hn : 1 ≤ N) (ha : N ≤ A) (hk : k ≤ 260)
    (hl : 4*N^k ≤ Real.exp N) (hu : 0 ≤ u) (hv : σ ≤ readingLimit A*u) :
    4*N^k*σ ≤ Real.exp A*(Real.exp A*u) := by
  have hp := zero_lt_one.trans_le hn
  have hp' := hp.trans_le ha
  have he : 4*N^k*readingLimit A ≤ Real.exp (2*A) := by
    unfold readingLimit
    rcases le_total (Real.exp (2*A)/(4*A^260)) (Real.exp A) with h|h
    · rw [max_eq_left h,two_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hl.trans (Real.exp_le_exp.mpr ha)) (Real.exp_pos _).le
    rw [max_eq_right h]
    calc
      _ ≤ 4*A^260*(Real.exp (2*A)/(4*A^260)) := by
        have h₁ := hn.trans ha
        gcongr
        exact (pow_le_pow_left₀ hp.le ha k).trans (pow_le_pow_right₀ h₁ hk)
      _ = Real.exp (2*A) := mul_div_cancel₀ _ (by positivity)
  have hh := mul_le_mul_of_nonneg_right he hu
  rw [mul_assoc (4*N^k),two_mul,Real.exp_add,mul_assoc (Real.exp A)] at hh
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans hh

theorem readingLimit_growth (hb : 0 < β) :
    ∀ᶠ A : ℝ in atTop, Real.exp ((2-β)*A) ≤ readingLimit A := by
  have hf := (tendsto_id.const_mul_atTop hb).eventually
    ((Real.tendsto_exp_div_pow_atTop 260).eventually
      (eventually_ge_atTop (4/β^260)))
  filter_upwards [hf,eventually_gt_atTop (0:ℝ)] with A hl ha
  change 4/β^260 ≤ Real.exp (β*A)/(β*A)^260 at hl
  have h : 4*A^260 ≤ Real.exp (β*A) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),mul_pow] at hl
    apply le_of_mul_le_mul_right _ (by positivity : 0 < β^260)
    convert hl using 1
    ring
  refine le_trans ?_ (le_max_right _ _)
  rw [sub_mul,Real.exp_sub]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h

end Critical
