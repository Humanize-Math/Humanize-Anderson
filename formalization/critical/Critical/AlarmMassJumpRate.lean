import Critical.AlarmMassInserted

/-! The cutoff-dependent potential bound costs two powers of the
inverse microscopic time. A completion radius linear in the total
length absorbs both, before the variance comparison. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout
open scoped FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 880000

variable {β F κ n τ δ K M J D Q : ℝ} (s : Setup β)

private theorem exp_insert (hd : 0 < δ) (hm : 0 ≤ M) (hK : 0 ≤ K) (hn : 0 ≤ n)
    (ht : Real.exp (-6*n) ≤ τ) (κ : ℝ) :
    insertionError δ κ M (K/τ) ≤ insertionError δ κ M K * Real.exp (12*n) := by
  let e := Real.exp (6*n)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have he' : Real.exp (-6*n) = e⁻¹ := by rw [neg_mul,Real.exp_neg]
  have hp := (Real.exp_pos _).trans_le ht
  have hh : K/τ ≤ K*e := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [he'] at ht
    exact (inv_anti₀ (by unfold e; positivity) ht).trans_eq (inv_inv e)
  have h₁ := add_le_add hh hh
  have h₂ : 1+K/τ/δ ≤ e + K*e/δ := add_le_add he (div_le_div_of_nonneg_right hh hd.le)
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by unfold e; positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (add_nonneg
    (remote_nonneg hd κ 1) (remote_nonneg hd κ 2))
  have h₅ := stateCost_nonneg hd κ
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2*M*stateCost δ κ)).trans_eq ?_
  rw [show Real.exp (12*n) = e*e by unfold e; rw [← Real.exp_add]; congr 1; ring]
  unfold insertionError
  ring

private theorem poly_small (A : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℝ in atTop, A*(n^k*Real.exp (-b*n)) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) b hb).const_mul A
  rw [mul_zero] at ht
  simpa only [Real.rpow_natCast,neg_mul] using
    (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))

theorem jump_rate (hk : 0 < κ) (hF : 24 ≤ κ/6/16*F) :
    ∀ᶠ n : ℝ in atTop, ∀ {τ : ℝ}, Real.exp (-6*n) ≤ τ →
      n^8*jumpFee s κ τ (F*n) (Real.exp (-(β/2)*n)) ≤ 1 := by
  have hd : 0 < 10*s.δ := mul_pos (by norm_num) s.pos
  have hM : 0 ≤ 4*s.M := mul_nonneg (by norm_num) s.nonneg
  have hJ : 0 ≤ jumpSize s κ := mul_nonneg hM (sq_nonneg _)
  have he := insertionError_nonneg hd hM s.bound κ
  have h₀ : 0 < F := pos_of_mul_pos_right (by linarith only [hF] : 0 < κ/6/16*F) (by positivity)
  let A := 2*((jumpSize s κ)^2*(2*4+1)^4)*(2*F+1)^4
  let B := 4*jumpSize s κ*insertionError (10*s.δ) κ (4*s.M) s.potential*packing (κ/6/16)
  filter_upwards [eventually_ge_atTop (1:ℝ),poly_small A 12 (half_pos s.beta),
    poly_small B 8 (by norm_num : (0:ℝ) < 12)] with n hn h₁ h₂
  intro τ ht
  have hn' := zero_le_one.trans hn
  have h₃ := pow_le_pow_left₀ (by positivity)
    (by linarith only [hn] : 2*(F*n)+1 ≤ (2*F+1)*n) 4
  have h₄ := exp_insert hd hM s.bound hn' ht κ
  have h₅ : Real.exp (12*n) * Real.exp (-(κ/6/16)*(F*n)) ≤ Real.exp (-12*n) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hF hn']
  have h₆ := (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos (-(κ/6/16)*(F*n))).le).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₅ he))
  unfold jumpFee regionalCost
  rw [mul_add]
  refine le_trans (b := 1/2+1/2) (add_le_add ?_ ?_) (by norm_num)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
      (by positivity)) (by positivity)).trans (le_trans (le_of_eq ?_) h₁)
    unfold A
    ring
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₆ (by positivity)) (packing_nonneg _))
      (by positivity)).trans (le_trans (le_of_eq ?_) h₂)
    unfold B
    ring

theorem jump_pay (hn : 2 ≤ n) (hl : 1 ≤ Real.log n) (hK : 2 ≤ K) (l : ℕ)
    (hQ : n^8 * Q ≤ 1) (hq : 0 ≤ Q) (hD : D ≤ 1) :
    (1+1/n^3)*Q + (1/n^3)^2*D ≤ (1/n^3)*(rate K l n/n/n) := by
  have hn₀ : 1 ≤ n := by linarith only [hn]
  have hn' := zero_lt_one.trans_le hn₀
  have hs : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨hn'.le,by nlinarith only [hn]⟩
  have hu : 2 ≤ rate K l n * n := by
    rw [rate,← Real.sqrt_eq_rpow,mul_assoc,div_mul_eq_mul_div]
    refine hK.trans (le_mul_of_one_le_right (by linarith only [hK]) ?_)
    exact (one_le_div (Real.sqrt_pos.mpr hn')).mpr
      (hs.trans (le_mul_of_one_le_left hn'.le (one_le_pow₀ hl)))
  have hh : 1/n^3 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ hn₀
  have hv : n^6*((1+1/n^3)*Q) ≤ 1 := by
    refine le_trans ?_ hQ
    rw [← mul_assoc,show n^8 = n^6*n^2 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith only [hn,hh]) (by positivity)) hq
  apply le_of_mul_le_mul_left _ (pow_pos hn' 6)
  rw [mul_add,show n^6*((1/n^3)^2*D) = D by field_simp; ring,
    show n^6*(1/n^3*(rate K l n/n/n)) = rate K l n*n by field_simp; ring]
  linarith only [hv,hD,hu]

end Critical.Shield.Alarm.Mass
