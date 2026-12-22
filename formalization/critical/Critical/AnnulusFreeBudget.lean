import Critical.AnnulusFreeCenter

/-! Explicit absorption of the finite overlap costs into a prescribed
power of the ratio of scales. -/
noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 450000
variable {b L : ℕ} {P Q X Y d : ℝ}

theorem row_bound (hq : 4096 ≤ Q) (hp : 0 ≤ P) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : colours b ≤ Q) (hk : tileCost ≤ Q) (hs : (size L)⁻¹ ≤ 4*P)
    (hd : |d| ≤ Q*Y) :
    rowCost b L (Q*X) (Q*Y) (Q*P) Q d ≤ Q^7 * (X*Y*P) := by
  have hn : 0 ≤ Q := by linarith
  have h₁ : 1 ≤ Q := by linarith
  have hr := colours_nn b
  have ht := tileCost_nn
  have hz : 0 ≤ size L := sq_nonneg _
  have h₄ : Q^4 ≤ Q^6 := pow_le_pow_right₀ h₁ (by decide)
  unfold rowCost
  rw [div_eq_mul_inv]
  calc
    _ ≤ Q*Y * (Q*(16*(Q*X)*(Q*P))) +
        Q*((Q*(254*(Q*X)*(Q*Y)*Q))*(Q*(4*P))) := by gcongr
    _ = (16*Q^4 + 1016*Q^6) * (X*Y*P) := by ring
    _ ≤ Q^7 * (X*Y*P) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [pow_succ Q 6]
      linarith only [h₄,mul_le_mul_of_nonneg_left hq (show 0 ≤ Q^6 by positivity),
        show 0 ≤ Q^6 by positivity]

variable {α : Type*} [Fintype α] {R g d₀ m : ℝ} {a e : α → ℝ}

theorem delivery_reserve (hq : 4096 ≤ Q) (hp : 0 ≤ P) (hr : 0 ≤ R) (hg : 0 < g)
    (hc : colours b ≤ Q) (hk : tileCost ≤ Q) (hs : (size L)⁻¹ ≤ 4*P)
    (hn : (Fintype.card α:ℝ) ≤ Q) (hd : g/8 ≤ |d₀|)
    (ha : ∀ i, |a i| ≤ Q*g) (he : ∀ i, |e i| ≤ Q*(R*g)) :
    delivery b L Q (Q*P) (Q*P) (Q*R) Q (Q*g) (Q*(R*g)) d₀ m a e ≤
      Q^16 * (P*R + |m|/g) - Q^14*(P*R) := by
  have h₀ : 0 ≤ Q := by linarith
  have h₁ : 1 ≤ Q := by linarith
  have h₂ : Q^3 ≤ Q^8 := pow_le_pow_right₀ h₁ (by decide)
  have h₃ : Q^9 ≤ Q^16 := pow_le_pow_right₀ h₁ (by decide)
  have h₄ : 64*Q^8 ≤ Q^16 := by
    refine le_trans ?_ h₃
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hs' : 64*Q^8 + Q^14 ≤ Q^16 := by
    have hl : Q^8 ≤ Q^14 := pow_le_pow_right₀ h₁ (by decide)
    have he : Q^15 ≤ Q^16 := pow_le_pow_right₀ h₁ (by decide)
    rw [show Q^15 = Q*Q^14 by ring] at he
    linarith only [mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ Q^14),hl,he,show 0 ≤ Q^14 by positivity]
  have hi : |d₀⁻¹| ≤ 8/g := by
    rw [abs_inv,← one_div,div_le_div_iff₀ (by linarith) hg]
    linarith
  have hi' : |m/(2*d₀)| ≤ 4*(|m|/g) := by
    rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) hg]
    calc
      |m| * g ≤ |m| * (8*|d₀|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := by ring
  have hh (i : α) : rowCost b L Q (Q*(R*g)) (Q*P) Q (e i) +
      rowCost b L (Q*R) (Q*g) (Q*P) Q (a i) ≤ 2*Q^7*(R*g*P) := by
    have h := row_bound hq hp (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg hr hg.le) hc hk hs (he i)
    rw [mul_one,one_mul] at h
    exact (add_le_add h (row_bound hq hp hr hg.le hc hk hs (ha i))).trans_eq (by ring)
  have h₅ := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h₅
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  have h₇ := colours_nn b
  have h₈ : 0 ≤ |m|/g := by positivity
  unfold delivery
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul hi' (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (mul_nonneg (by norm_num) h₈)))
    (mul_le_mul_of_nonneg_left h₆ (abs_nonneg _))) ?_
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (by positivity))) ?_
  calc
    _ = (16*Q^3 + 16*Q^8)*(P*R) + (64*Q^3)*(|m|/g) := by field_simp; ring
    _ ≤ Q^16 * (P*R + |m|/g) - Q^14*(P*R) := by
      have h₉ : 0 ≤ Q^8 := by positivity
      rw [show Q^16 * (P*R + |m|/g) - Q^14*(P*R) =
        (Q^16-Q^14)*(P*R)+Q^16*(|m|/g) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) h₈)

theorem delivery_bound (hq : 4096 ≤ Q) (hp : 0 ≤ P) (hr : 0 ≤ R) (hg : 0 < g)
    (hc : colours b ≤ Q) (hk : tileCost ≤ Q) (hs : (size L)⁻¹ ≤ 4*P)
    (hn : (Fintype.card α:ℝ) ≤ Q) (hd : g/8 ≤ |d₀|)
    (ha : ∀ i, |a i| ≤ Q*g) (he : ∀ i, |e i| ≤ Q*(R*g)) :
    delivery b L Q (Q*P) (Q*P) (Q*R) Q (Q*g) (Q*(R*g)) d₀ m a e ≤
      Q^16 * (P*R + |m|/g) :=
  le_trans (delivery_reserve hq hp hr hg hc hk hs hn hd ha he)
    (sub_le_self _ (mul_nonneg (by positivity) (mul_nonneg hp hr)))

end Critical.Tangent.FreeSum
