import FixedMass.PhysicalNonlinearMeshRates
import FixedMass.PhysicalRareStartCovariance

/-! The logarithmic localization radius and an exponentially small
integration excess give the quantitative marked clock-window rate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2700000 in
theorem exists_eventually_markedClockWindow_rate_parameters
    {B γ D J c₀ ℓ₀ : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hJ : 0 < J) (hc₀ : 0 < c₀) (hℓ₀ : 0 ≤ ℓ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ {q ℓ z H : ℝ},
      c₀*L^(-(20:ℝ)) ≤ q → q ≤ 1 → 0 ≤ ℓ → ℓ ≤ ℓ₀ → 0 ≤ z → 0 < H →
      let u := 1+|Real.log q|
      ∃ (n₀ τ e : ℝ), 1 ≤ n₀ ∧ 0 ≤ τ ∧ 0 < e ∧
        ℓ*(B*H*(z+Real.exp (-(γ*n₀))+n₀^4*q^2*Real.sqrt (τ/L)))+e ≤ C*H*(z+u^4*q^2+q^3) ∧
        ℓ*H*D*n₀^4*Real.exp (-τ)/e ≤ Real.exp (-(J*L)) := by
  let k := 1+3/γ
  let U := 1+|Real.log c₀|+20
  let C := 1+ℓ₀*B+ℓ₀*B*k^4*Real.sqrt (J+2)
  have hk : 1 ≤ k := le_add_of_nonneg_right (div_nonneg (by norm_num) hγ.le)
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hγk : 3 ≤ γ*k := by
    dsimp only [k]
    rw [mul_add,mul_one,show γ*(3/γ) = 3 by field_simp [hγ.ne']]
    exact le_add_of_nonneg_left hγ.le
  have hLog : Tendsto (fun L : ℝ => Real.log L/L) atTop (𝓝 0) := by
    simpa only [one_mul,add_zero,pow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hLog₀ : Tendsto (fun L : ℝ => (3*(|Real.log c₀|+20)*(1+Real.log L))/L) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.const_mul (3*(|Real.log c₀|+20))).add (hLog.const_mul (3*(|Real.log c₀|+20)))
    have hEq : (fun L : ℝ => (3*(|Real.log c₀|+20))*L⁻¹+(3*(|Real.log c₀|+20))*(Real.log L/L)) =
        fun L => 3*(|Real.log c₀|+20)*(1+Real.log L)/L := by
      funext L
      simp only [div_eq_mul_inv]
      ring
    simpa only [mul_zero,add_zero,hEq] using h
  have hDecay : Tendsto (fun L : ℝ => (ℓ₀*D*k^4*U^4)*L^4*Real.exp (-L)) atTop (𝓝 0) := by
    simpa only [← mul_assoc,mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (ℓ₀*D*k^4*U^4)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hLog₀.eventually (Iio_mem_nhds zero_lt_one),
    hDecay.eventually (Iio_mem_nhds zero_lt_one)] with L hL hLogL hDL
  intro q ℓ z H hqLo hqHi hℓ hℓHi hz hH u
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < q := (mul_pos hc₀ (Real.rpow_pos_of_pos hL₀ _)).trans_le hqLo
  let n₀ := k*u
  let τ := (J+2)*L
  let e := H*Real.exp (-L)
  have hu : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hn : 1 ≤ n₀ := hk.trans (le_mul_of_one_le_right hk₀ hu)
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hLogQ := nonlinear_abs_log_le_of_lower_power hL hc₀ (by norm_num : (0:ℝ) ≤ 20) hqLo hqHi
  have hLogCut : 3*(|Real.log c₀|+20)*(1+Real.log L) ≤ L := by
    exact ((div_lt_iff₀ hL₀).1 (show (3*(|Real.log c₀|+20)*(1+Real.log L))/L < 1 from hLogL)).le.trans_eq (one_mul _)
  have hExpQ : Real.exp (-L) ≤ q^3 := by
    rw [← Real.exp_log hq,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hqLog := Real.log_nonpos hq.le hqHi
    rw [abs_of_nonpos hqLog] at hLogQ
    norm_num
    nlinarith only [hLogCut,hLogQ]
  have hExpN : Real.exp (-(γ*n₀)) ≤ q^3 := by
    rw [← Real.exp_log hq,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h : 3*u ≤ γ*n₀ := by
      dsimp only [n₀]
      exact (mul_le_mul_of_nonneg_right hγk hu₀).trans_eq (by ring)
    have h' : -Real.log q ≤ u := (neg_le_abs _).trans (le_add_of_nonneg_left zero_le_one)
    norm_num
    linarith only [h,h']
  have hUlog : u ≤ U*L := by
    have hLog' := Real.log_le_sub_one_of_pos hL₀
    have hMul := mul_le_mul_of_nonneg_left (show 1+Real.log L ≤ L by linarith only [hLog'])
      (show 0 ≤ |Real.log c₀|+20 by positivity)
    dsimp only [u,U]
    nlinarith only [hLogQ,hMul,hL,mul_nonneg (abs_nonneg (Real.log c₀)) (Real.log_nonneg hL)]
  have hPalette : ℓ*D*n₀^4*Real.exp (-L) ≤ 1 := by
    have hNpow : n₀^4 ≤ (k*(U*L))^4 := pow_le_pow_left₀ (zero_le_one.trans hn)
      (mul_le_mul_of_nonneg_left hUlog hk₀) 4
    refine ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hℓHi hD)
      hNpow (pow_nonneg (zero_le_one.trans hn) 4) (by positivity)) (Real.exp_nonneg _)).trans_eq ?_).trans
      (show (ℓ₀*D*k^4*U^4)*L^4*Real.exp (-L) ≤ 1 from hDL.le)
    ring
  have hτL : τ/L = J+2 := mul_div_cancel_right₀ _ hL₀.ne'
  have hCoe₀ : ℓ₀*B ≤ C := by dsimp only [C]; linarith only [show 0 ≤ ℓ₀*B*k^4*Real.sqrt (J+2) by positivity]
  have hCoe₁ : ℓ₀*B*k^4*Real.sqrt (J+2) ≤ C := by dsimp only [C]; linarith only [mul_nonneg hℓ₀ hB]
  have hCoe₂ : ℓ₀*B+1 ≤ C := by dsimp only [C]; linarith only [show 0 ≤ ℓ₀*B*k^4*Real.sqrt (J+2) by positivity]
  refine ⟨n₀,τ,e,hn,hτ,he,?_,?_⟩
  · rw [hτL]
    have hMain : 0 ≤ B*H*(z+Real.exp (-(γ*n₀))+n₀^4*q^2*Real.sqrt (J+2)) := by positivity
    have hExp := mul_le_mul_of_nonneg_left hExpQ hH.le
    refine (add_le_add (mul_le_mul_of_nonneg_right hℓHi hMain) hExp).trans ?_
    have hOne := mul_le_mul_of_nonneg_left hExpN (show 0 ≤ ℓ₀*(B*H) by positivity)
    calc
      _ ≤ H*(ℓ₀*B*z+(ℓ₀*B*k^4*Real.sqrt (J+2))*(u^4*q^2)+(ℓ₀*B+1)*q^3) := by
        dsimp only [n₀] at hOne ⊢
        linarith only [hOne]
      _ ≤ C*H*(z+u^4*q^2+q^3) := by
        have h₀ := mul_le_mul_of_nonneg_right hCoe₀ hz
        have h₁ := mul_le_mul_of_nonneg_right hCoe₁ (show 0 ≤ u^4*q^2 by positivity)
        have h₂ := mul_le_mul_of_nonneg_right hCoe₂ (pow_nonneg hq.le 3)
        exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₀ h₁) h₂) hH.le).trans_eq (by ring)
  · have hExp : Real.exp (-τ) = Real.exp (-(J*L))*Real.exp (-L)*Real.exp (-L) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      dsimp only [τ]
      ring
    calc
      _ = (ℓ*D*n₀^4*Real.exp (-L))*Real.exp (-(J*L)) := by
        dsimp only [e]
        rw [hExp]
        field_simp [hH.ne',Real.exp_ne_zero]
        <;> ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPalette (Real.exp_nonneg _)

end FixedMass
