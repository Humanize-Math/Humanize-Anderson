import Critical.AnnulusBallPieces

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory Filter
set_option maxHeartbeats 360000

def offsetGain (κ : ℝ) : ℝ := min 1 κ/1024

theorem offset_pos {κ : ℝ} (hκ : 0 < κ) : 0 < offsetGain κ :=
  div_pos (lt_min zero_lt_one hκ) (by norm_num)

theorem offset_le (κ : ℝ) : offsetGain κ ≤ 1/4 :=
  (div_le_div_of_nonneg_right (min_le_left (1:ℝ) κ) (by norm_num : (0:ℝ) ≤ 1024)).trans (by norm_num)

/-- A scale-dependent exponent used only for the final conditional-moment estimate. -/
def offsetDegree (κ A : ℝ) : ℕ :=
  if h : 1 < A then
    (exists_nat_pow_near (x:=max 1 (Real.exp (offsetGain κ*A))) (le_max_left _ _) h).choose+1
  else 0

theorem degree_range {κ A : ℝ} (hκ : 0 < κ) (ha : 1 < A) :
    Real.exp (offsetGain κ*A) ≤ A^offsetDegree κ A ∧
    A^offsetDegree κ A ≤ A*Real.exp (offsetGain κ*A) := by
  let X := Real.exp (offsetGain κ*A)
  have he : 1 ≤ X := Real.one_le_exp_iff.mpr
    (mul_nonneg (offset_pos hκ).le (zero_le_one.trans ha.le))
  have hs := exists_nat_pow_near (x:=max 1 X) (le_max_left _ _) ha
  have hh := hs.choose_spec
  unfold offsetDegree
  rw [dif_pos ha]
  refine ⟨(le_max_right _ _).trans hh.2.le,?_⟩
  rw [pow_succ']
  have hh₀ : A^hs.choose ≤ X := hh.1.trans_eq (max_eq_right he)
  exact mul_le_mul_of_nonneg_left hh₀ (zero_le_one.trans ha.le)

/-- The first piece may cost a small exponential factor. Its coefficient
is smaller than the gain from the local conditional tail. -/
theorem flexible_fee {κ : ℝ} (hκ : 0 < κ) (D : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ d : ℕ, A^d ≤ A^D*Real.exp (offsetGain κ*A) →
      ∀ {H c : ℝ}, 0 ≤ H →
      7^4 * (fee 128 A (min 1 κ) (256*(c+2)) (A^d*H) (Real.exp (c*A)*H)
        + (A^36)⁻¹*H) ≤ (A^32)⁻¹*H := by
  let k := min 1 κ
  have hk : 0 < k := lt_min zero_lt_one hκ
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(D+36)) (k/512)
    (by positivity)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hs := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(36:ℕ)) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht,hs,eventually_ge_atTop (2/k),eventually_ge_atTop (10:ℝ)]
    with A ha he hq h₀
  intro d hd H c hH
  have hi : 0 < A := by linarith only [h₀]
  have h₁ : (2*Real.exp (-k*A))^(1/(128:ℝ)) ≤ Real.exp (-(k/256)*A) := by
    refine (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
        linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le) (by norm_num : (0:ℝ) ≤ 1/128)).trans ?_
    rw [←Real.exp_add,←Real.exp_mul]
    exact Real.exp_le_exp.mpr (by linarith only [(div_le_iff₀ hk).mp hq])
  have h₂ : (Real.exp (-(256*(c+2))*A)/Real.exp (-k*A))^(1/(2*(128:ℝ))) *
      Real.exp (c*A) ≤ Real.exp (-A) := by
    rw [←Real.exp_sub,←Real.exp_mul,←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right (show k ≤ 1 from min_le_left _ _) hi.le,hi])
  have h₃ : (2*Real.exp (-k*A))^(1/(128:ℝ)) * A^d ≤ (A^36)⁻¹ := by
    refine (mul_le_mul h₁ hd (by positivity) (Real.exp_pos _).le).trans ?_
    have ht : Real.exp (-(k/256)*A)*Real.exp (offsetGain κ*A) ≤ Real.exp (-(k/512)*A) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      change -(k/256)*A+(k/1024)*A ≤ _
      linarith only [mul_pos hk hi]
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A^D)).trans ?_
    rw [←one_div,le_div_iff₀ (by positivity),mul_right_comm,←pow_add]
    simpa only [Real.rpow_natCast] using ha
  have h₄ : Real.exp (-A) ≤ (A^36)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast,neg_one_mul] using he
  unfold fee
  rw [Nat.cast_ofNat,←mul_assoc _ (A^d),←mul_assoc _ (Real.exp (c*A))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h₃ hH) (mul_le_mul_of_nonneg_right (h₂.trans h₄) hH))
      le_rfl) (by norm_num : (0:ℝ) ≤ 7^4)).trans ?_
  have h₅ : 7^4*3 ≤ A^4 := (show (7:ℝ)^4*3 ≤ 10^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) h₀ _)
  convert (mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ (A^36)⁻¹ * H)) using 1
  · ring
  field_simp
  ring

end Critical.Tangent.Even
