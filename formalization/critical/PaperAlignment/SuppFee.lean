import Critical.AnnulusBallPieces

/-! The cutoff probability exponent 2p(c+2) depends only on the moment
and crude growth exponent. It is independent of the requested power,
the number of events and the polynomial loss of the local pieces. -/
noncomputable section
namespace Critical.SmallBall
open MeasureTheory ProbabilityTheory Filter Set Tangent.Even
set_option maxHeartbeats 420000

def exponent (p : ℕ) (c : ℝ) := 2*(p:ℝ)*(c+2)

theorem fee_all {κ : ℝ} (hκ : 0 < κ) {p : ℕ} (hp : 2 ≤ p) (D v o : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∀ {H c : ℝ}, 0 ≤ H →
      n^o * (fee p n (min 1 κ) (exponent p c) (n^D*H) (Real.exp (c*n)*H)
        + (n^(v+o+1))⁻¹*H) ≤ (n^v)⁻¹*H := by
  let k := min 1 κ
  let a := v+o+1
  have hk : 0 < k := lt_min zero_lt_one hκ
  have h₀ : 2 ≤ (p:ℝ) := by exact_mod_cast hp
  have h₀' : 0 < (p:ℝ) := by linarith only [h₀]
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(D+a)) (k/(2*p))
    (by positivity)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hs := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑a) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht,hs,eventually_ge_atTop (2/k),eventually_ge_atTop (3:ℝ)]
    with n ha he hq hn
  intro H c hH
  have hi : 0 < n := by linarith only [hn]
  have h₁ : (2*Real.exp (-k*n))^(1/(p:ℝ)) ≤ Real.exp (-(k/(2*p))*n) := by
    refine (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
        linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le) (by positivity : 0 ≤ 1/(p:ℝ))).trans ?_
    rw [←Real.exp_add,←Real.exp_mul]
    apply Real.exp_le_exp.mpr
    field_simp
    rw [show -(k*n)/(2*(p:ℝ)) = (-(k*n)/2)/(p:ℝ) by ring,div_le_div_iff_of_pos_right h₀']
    linarith only [(div_le_iff₀ hk).mp hq]
  have h₂ : (Real.exp (-exponent p c*n)/Real.exp (-k*n))^(1/(2*(p:ℝ))) *
      Real.exp (c*n) ≤ Real.exp (-n) := by
    rw [←Real.exp_sub,←Real.exp_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold exponent
    field_simp
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show k ≤ 1 from min_le_left _ _) hi.le,
      mul_le_mul_of_nonneg_right h₀ hi.le,hi]
  have h₃ : (2*Real.exp (-k*n))^(1/(p:ℝ)) * n^D ≤ (n^a)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ n^D)).trans ?_
    rw [←one_div,le_div_iff₀ (by positivity),mul_assoc,←pow_add,mul_comm]
    simpa only [Real.rpow_natCast] using ha
  have h₄ : Real.exp (-n) ≤ (n^a)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity),mul_comm]
    simpa only [Real.rpow_natCast,neg_one_mul] using he
  unfold fee
  rw [←mul_assoc _ (n^D),←mul_assoc _ (Real.exp (c*n))]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right h₃ hH) (mul_le_mul_of_nonneg_right (h₂.trans h₄) hH))
      le_rfl) (by positivity : 0 ≤ n^o)).trans ?_
  have h₅ := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ n^o*((n^a)⁻¹ * H))
  refine le_trans (by linarith only : n^o*((n^a)⁻¹*H + (n^a)⁻¹*H + (n^a)⁻¹*H) ≤
    3*(n^o*((n^a)⁻¹*H))) (h₅.trans_eq ?_)
  unfold a
  rw [pow_succ,pow_add]
  field_simp
  ring

end Critical.SmallBall
