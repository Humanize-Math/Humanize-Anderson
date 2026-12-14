import FixedMass.FactorialMomentMGF
import FixedMass.ScreeningLocalBernsteinTail

/-! The two different scales in v9, §5.2. Moment growth of one
localized cell controls the excess above a cutoff proportional to
the offset, with factorial moments at the smaller growth scale. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_exp_abs_of_linear_moment_growth {X : Ω → ℝ} (hX : Measurable X)
    {S D t : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hPow : ∀ n : ℕ, Integrable (fun p ↦ |X p|^n) μ)
    (hMom : ∀ n : ℕ, (∫ p, |X p|^n ∂μ) ≤ (S+D*n)^n)
    (hβ : 2*t*D*Real.exp 1 ≤ 1/2) :
    Integrable (fun p ↦ Real.exp (t*|X p|)) μ ∧
      (∫ p, Real.exp (t*|X p|) ∂μ) ≤ Real.exp (2*t*S)+2 := by
  let F (n : ℕ) (p : Ω) := (t*|X p|)^n/(n.factorial : ℝ)
  let A (n : ℕ) := (2*t*S)^n/(n.factorial : ℝ)
  let B (n : ℕ) := (2*t*D*Real.exp 1)^n
  have hFI (n : ℕ) : Integrable (F n) μ := by
    simp only [F,mul_pow,div_eq_mul_inv]
    exact ((hPow n).const_mul _).mul_const _
  have hF₀ (n : ℕ) (p : Ω) : 0 ≤ F n p := by dsimp only [F]; positivity
  have hB₀ : 0 ≤ 2*t*D*Real.exp 1 := by positivity
  have hAs : Summable A := NormedSpace.expSeries_div_summable ℝ _
  have hBs : Summable B := summable_geometric_of_norm_lt_one
    (by rw [Real.norm_of_nonneg hB₀]; exact hβ.trans_lt (by norm_num))
  have hDom (n : ℕ) : (∫ p, F n p ∂μ) ≤ A n+B n := by
    have hBase : (S+D*n)^n ≤ (2*S)^n+(2*(D*n))^n := by
      have hN : 0 ≤ D*(n : ℝ) := by positivity
      rcases le_total S (D*(n : ℝ)) with h | h
      · exact (pow_le_pow_left₀ (add_nonneg hS hN) (by linarith only [h]) n).trans
          (le_add_of_nonneg_left (pow_nonneg (by positivity) _))
      · exact (pow_le_pow_left₀ (add_nonneg hS hN) (by linarith only [h]) n).trans
          (le_add_of_nonneg_right (pow_nonneg (by positivity) _))
    have hExp := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have hE : Real.exp (n : ℝ) = (Real.exp 1)^n := by rw [← Real.exp_nat_mul,mul_one]
    rw [hE] at hExp
    have h1 : (∫ p, F n p ∂μ) = (t^n/(n.factorial : ℝ))*(∫ p, |X p|^n ∂μ) := by
      have hE' (p : Ω) : F n p = (t^n/(n.factorial : ℝ))*|X p|^n := by dsimp only [F]; rw [mul_pow,mul_div_right_comm]
      simp_rw [hE',integral_const_mul]
    rw [h1]
    refine (mul_le_mul_of_nonneg_left ((hMom n).trans hBase) (by positivity)).trans ?_
    calc
      _ = A n + (2*t*D)^n*((n : ℝ)^n/(n.factorial : ℝ)) := by
        dsimp only [A]
        simp only [mul_pow,mul_add,div_eq_mul_inv]
        ring
      _ ≤ A n + (2*t*D)^n*(Real.exp 1)^n :=
        add_le_add_left (mul_le_mul_of_nonneg_left hExp (by positivity)) _
      _ = _ := by simp only [B,mul_pow]
  have hS' : Summable (fun n ↦ ∫ p, ‖F n p‖ ∂μ) := by
    apply (hAs.add hBs).of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    intro n
    simpa only [Real.norm_of_nonneg (hF₀ _ _)] using hDom n
  have hExpSeries (x : ℝ) : Real.exp x = ∑' n : ℕ, x^n/(n.factorial : ℝ) :=
    ((NormedSpace.expSeries_div_hasSum_exp ℝ x).tsum_eq.trans (congrFun Real.exp_eq_exp_ℝ x).symm).symm
  have hEq (p : Ω) : Real.exp (t*|X p|) = ∑' n, F n p := hExpSeries _
  have hFin : Integrable (fun p ↦ Real.exp (t*|X p|)) μ := by
    refine ⟨(hX.abs.const_mul t).exp.aestronglyMeasurable,?_⟩
    have hE (p : Ω) : ‖Real.exp (t*|X p|)‖ₑ = ∑' n, ‖F n p‖ₑ := by
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le,hEq]
      have hS'' : Summable (fun n ↦ F n p) := NormedSpace.expSeries_div_summable ℝ _
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hF₀ _ _) hS'']
      exact tsum_congr fun n ↦ (Real.enorm_eq_ofReal (hF₀ n p)).symm
    change (∫⁻ p, ‖Real.exp (t*|X p|)‖ₑ ∂μ) < ∞
    simp_rw [hE]
    rw [lintegral_tsum (fun n ↦ (hFI n).aestronglyMeasurable.enorm)]
    have hF (n : ℕ) : (∫⁻ p, ‖F n p‖ₑ ∂μ) =
        ENNReal.ofReal (∫ p, ‖F n p‖ ∂μ) := (ofReal_integral_norm_eq_lintegral_enorm (hFI n)).symm
    simp_rw [hF]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hS']
    exact ENNReal.ofReal_lt_top
  refine ⟨hFin,?_⟩
  simp_rw [hEq]
  rw [← integral_tsum_of_summable_integral_norm hFI hS']
  have hC := (hasSum_integral_of_summable_integral_norm hFI hS').summable
  have hA : (∑' n, A n) = Real.exp (2*t*S) := (hExpSeries _).symm
  have hB : (∑' n, B n) ≤ 2 := by
    dsimp only [B]
    rw [tsum_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hB₀]; exact hβ.trans_lt (by norm_num))]
    have hpos : 0 < 1-2*t*D*Real.exp 1 := by linarith only [hβ]
    rw [← one_div,div_le_iff₀ hpos]
    linarith only [hβ]
  refine (hC.tsum_le_tsum hDom (hAs.add hBs)).trans ?_
  rw [hAs.tsum_add hBs,hA]
  exact add_le_add_left hB _

def nonlinearCellTruncation (S x : ℝ) : ℝ := max (-2*S) (min (2*S) x)

theorem abs_nonlinearCellTruncation_le {S : ℝ} (hS : 0 ≤ S) (x : ℝ) :
    |nonlinearCellTruncation S x| ≤ 2*S := by
  unfold nonlinearCellTruncation
  exact abs_le.2 ⟨(by linarith only [le_max_left (-2*S) (min (2*S) x)]),
    max_le (by linarith only [hS]) (min_le_left _ _)⟩

theorem abs_sub_nonlinearCellTruncation_eq {S : ℝ} (hS : 0 ≤ S) (x : ℝ) :
    |x-nonlinearCellTruncation S x| = max 0 (|x|-2*S) := by
  unfold nonlinearCellTruncation
  by_cases hh : 2*S ≤ x
  · have hx : 0 ≤ x := (mul_nonneg (by norm_num) hS).trans hh
    rw [min_eq_left hh,max_eq_right (by linarith only [hS]),abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr hh),max_eq_right (sub_nonneg.mpr hh)]
  · rw [min_eq_right (le_of_not_ge hh)]
    by_cases hl : x ≤ -2*S
    · have hx : x ≤ 0 := by linarith only [hS,hl]
      rw [max_eq_left hl,abs_of_nonpos hx,abs_of_nonpos (sub_nonpos.mpr hl),
        max_eq_right (by linarith only [hl])]
      ring
    · rw [max_eq_right (le_of_not_ge hl),sub_self,abs_zero,max_eq_left]
      exact sub_nonpos.mpr (abs_le.mpr ⟨by linarith only [lt_of_not_ge hl],le_of_not_ge hh⟩)

set_option maxHeartbeats 1300000 in
theorem nonlinearCellExcess_integrable_exp_abs_of_linear_moment_growth
    {X : Ω → ℝ} (hX : Measurable X) {S D : ℝ} (hS : 0 ≤ S) (hD : 0 < D)
    (hPow : ∀ n : ℕ, Integrable (fun p ↦ |X p|^n) μ)
    (hMom : ∀ n : ℕ, (∫ p, |X p|^n ∂μ) ≤ (S+D*n)^n) :
    let a := (4*Real.exp 1*D)⁻¹
    let H (p : Ω) := X p - nonlinearCellTruncation S (X p)
    Integrable (fun p ↦ Real.exp (a*|H p|)) μ ∧
      (∫ p, Real.exp (a*|H p|) ∂μ) ≤ 4 := by
  intro a H
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha' : 2*a*D*Real.exp 1 = 1/2 := by
    dsimp only [a]
    field_simp [hD.ne',(Real.exp_pos 1).ne'] <;> ring
  obtain ⟨hI,hM⟩ := integrable_exp_abs_of_linear_moment_growth hX hS hD.le ha.le hPow hMom ha'.le
  let α := 2*a*S
  have hα : 0 ≤ α := by dsimp only [α]; positivity
  let G (p : Ω) := 1+Real.exp (-α)*Real.exp (a*|X p|)
  have hGI : Integrable G μ := (integrable_const _).add (hI.const_mul _)
  have hH : Measurable H := hX.sub ((measurable_const.max (measurable_const.min hX)))
  have hP (p : Ω) : Real.exp (a*|H p|) ≤ G p := by
    change Real.exp (a*|X p-nonlinearCellTruncation S (X p)|) ≤ G p
    rw [abs_sub_nonlinearCellTruncation_eq hS]
    by_cases h : |X p| ≤ 2*S
    · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,Real.exp_zero]
      exact le_add_of_nonneg_right (show 0 ≤ Real.exp (-α)*Real.exp (a*|X p|) by positivity)
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      have hEq : a*(|X p|-2*S) = -α+a*|X p| := by dsimp only [α]; ring
      rw [hEq,Real.exp_add]
      exact le_add_of_nonneg_left zero_le_one
  have hHI : Integrable (fun p ↦ Real.exp (a*|H p|)) μ := hGI.mono'
    (hH.abs.const_mul a).exp.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hP p)
  refine ⟨hHI,(integral_mono hHI hGI hP).trans ?_⟩
  dsimp only [G]
  rw [integral_add (integrable_const (1:ℝ)) (hI.const_mul _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  have hE : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hα)
  calc
    _ ≤ 1+Real.exp (-α)*(Real.exp α+2) := add_le_add_left (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)) _
    _ = 2+2*Real.exp (-α) := by rw [mul_add,← Real.exp_add,neg_add_cancel,Real.exp_zero]; ring
    _ ≤ _ := by linarith only [hE]

private theorem integrable_abs_pow_of_integrable_exp_abs {X : Ω → ℝ} (hX : Measurable X)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun p ↦ Real.exp (a*|X p|)) μ) (n : ℕ) :
    Integrable (fun p ↦ |X p|^n) μ ∧ ∀ {M : ℝ}, (∫ p, Real.exp (a*|X p|) ∂μ) ≤ M →
      (∫ p, |X p|^n ∂μ) ≤ (n.factorial : ℝ)*M/a^n := by
  have hD (p : Ω) : |X p|^n ≤ ((n.factorial : ℝ)/a^n)*Real.exp (a*|X p|) := by
    have h := Real.pow_div_factorial_le_exp (a*|X p|) (mul_nonneg ha.le (abs_nonneg _)) n
    rw [mul_pow] at h
    have h' := (div_le_iff₀ (show 0 < (n.factorial : ℝ) by positivity)).mp h
    rw [div_mul_eq_mul_div]
    refine (le_div_iff₀ (pow_pos ha n)).mpr ?_
    exact (show |X p|^n*a^n = a^n*|X p|^n by ring).trans_le
      (h'.trans_eq (mul_comm _ _))
  have hDomI := hExp.const_mul ((n.factorial : ℝ)/a^n)
  have hI : Integrable (fun p ↦ |X p|^n) μ := hDomI.mono'
    (hX.abs.pow_const n).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hD p)
  refine ⟨hI,fun {M} hM ↦ (integral_mono hI hDomI hD).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem centered_nonlinearCellExcess_factorial_moments
    {X : Ω → ℝ} (hX : Measurable X) {S D : ℝ} (hS : 0 ≤ S) (hD : 0 < D)
    (hPow : ∀ n : ℕ, Integrable (fun p ↦ |X p|^n) μ)
    (hMom : ∀ n : ℕ, (∫ p, |X p|^n ∂μ) ≤ (S+D*n)^n) :
    let H (p : Ω) := X p - nonlinearCellTruncation S (X p)
    let Y (p : Ω) := H p - ∫ x, H x ∂μ
    let C := (16*Real.exp 5)*D
    Measurable Y ∧ (∫ p, Y p ∂μ) = 0 ∧ (∀ n : ℕ, Integrable (fun p ↦ |Y p|^n) μ) ∧
      (∀ n : ℕ, 1 ≤ n → (∫ p, |Y p|^n ∂μ) ≤ (n.factorial : ℝ)*C^n) := by
  intro H Y C
  let a := (4*Real.exp 1*D)⁻¹
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨hExp,hBound⟩ := nonlinearCellExcess_integrable_exp_abs_of_linear_moment_growth hX hS hD hPow hMom
  have hHm : Measurable H := hX.sub ((measurable_const.max (measurable_const.min hX)))
  have hYm : Measurable Y := hHm.sub_const _
  obtain ⟨hI,hD₁⟩ := integrable_abs_pow_of_integrable_exp_abs hHm ha hExp 1
  have hAbsI : Integrable (fun p ↦ |H p|) μ := by simpa only [pow_one] using hI
  have hHI : Integrable H μ :=
    (integrable_norm_iff hHm.aestronglyMeasurable).1 (by simpa only [Real.norm_eq_abs] using hAbsI)
  have hMean : (∫ p, Y p ∂μ) = 0 := by
    dsimp only [Y]
    rw [integral_sub hHI (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have hMeanBound : |∫ p, H p ∂μ| ≤ 4/a := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm H).trans (by
      simpa only [Real.norm_eq_abs,pow_one,Nat.factorial_one,Nat.cast_one,one_mul] using hD₁ hBound)
  let G (p : Ω) := Real.exp 4*Real.exp (a*|H p|)
  have hGI : Integrable G μ := hExp.const_mul _
  have hD (p : Ω) : Real.exp (a*|Y p|) ≤ G p := by
    dsimp only [G,Y]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) ha.le).trans ?_
    rw [mul_add,add_comm 4]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left hMeanBound ha.le).trans_eq
      (by field_simp [ha.ne'])) _
  have hE : Integrable (fun p ↦ Real.exp (a*|Y p|)) μ := hGI.mono'
    (hYm.abs.const_mul a).exp.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hD p)
  have hB : (∫ p, Real.exp (a*|Y p|) ∂μ) ≤ 4*Real.exp 4 := by
    refine (integral_mono hE hGI hD).trans ?_
    dsimp only [G]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hBound (Real.exp_nonneg _)).trans_eq (by ring)
  refine ⟨hYm,hMean,fun n ↦ (integrable_abs_pow_of_integrable_exp_abs hYm ha hE n).1,fun n hn ↦ ?_⟩
  refine ((integrable_abs_pow_of_integrable_exp_abs hYm ha hE n).2 hB).trans ?_
  have h₁ : 1 ≤ 4*Real.exp 4 := by have := Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 4); linarith
  have h₂ : 4*Real.exp 4 ≤ (4*Real.exp 4)^n := by simpa only [pow_one] using pow_le_pow_right₀ h₁ hn
  have hC : C = (4*Real.exp 4)/a := by
    dsimp only [C,a]
    rw [div_inv_eq_mul]
    calc
      _ = 16*(Real.exp (4+1))*D := by norm_num
      _ = _ := by rw [Real.exp_add]; ring
  rw [hC,div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)) (pow_nonneg ha.le _)

theorem centered_nonlinearCellExcess_local_mgf
    {X : Ω → ℝ} (hX : Measurable X) {S D : ℝ} (hS : 0 ≤ S) (hD : 0 < D)
    (hPow : ∀ n : ℕ, Integrable (fun p ↦ |X p|^n) μ)
    (hMom : ∀ n : ℕ, (∫ p, |X p|^n ∂μ) ≤ (S+D*n)^n) :
    let H (p : Ω) := X p - nonlinearCellTruncation S (X p)
    let Y (p : Ω) := H p - ∫ x, H x ∂μ
    let C := (16*Real.exp 5)*D
    ∀ {t : ℝ}, |t| * C ≤ 1/2 →
      Integrable (fun p ↦ Real.exp (t*Y p)) μ ∧ mgf Y μ t ≤ Real.exp (2*C^2*t^2) := by
  intro H Y C t ht
  obtain ⟨hYm,hMean,hI,hYMom⟩ := centered_nonlinearCellExcess_factorial_moments hX hS hD hPow hMom
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  exact centered_factorial_moment_local_mgf hYm hI hMean hC (fun n hn ↦ hYMom n (Nat.le_trans (by decide) hn)) ht

theorem centered_nonlinearCellTruncation_quadratic_mgf
    {X : Ω → ℝ} (hX : Measurable X) {S : ℝ} (hS : 0 ≤ S) (t : ℝ) :
    let T (p : Ω) := nonlinearCellTruncation S (X p)
    let Y (p : Ω) := T p - ∫ x, T x ∂μ
    Integrable (fun p ↦ Real.exp (t*Y p)) μ ∧ mgf Y μ t ≤ Real.exp ((4*S)^2*Real.exp 1*t^2) := by
  intro T Y
  let b := 4*S
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hTm : Measurable T := measurable_const.max (measurable_const.min hX)
  have hYm : Measurable Y := hTm.sub_const _
  have hT (p : Ω) : |T p| ≤ 2*S := abs_nonlinearCellTruncation_le hS _
  have hTI : Integrable T μ := (integrable_const (2*S)).mono' hTm.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hT p)
  have hTM : |∫ p, T p ∂μ| ≤ 2*S := by
    simpa only [Real.norm_eq_abs, measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := T)
        (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hT p)
  have hY (p : Ω) : |Y p| ≤ b := (abs_sub _ _).trans ((add_le_add (hT p) hTM).trans_eq (by dsimp only [b]; ring))
  have hMean : (∫ p, Y p ∂μ) = 0 := by
    dsimp only [Y]
    rw [integral_sub hTI (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have hUpper (p : Ω) : Real.exp (t*Y p) ≤ Real.exp (|t| * b) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hY p) (abs_nonneg _)))
  have hI : Integrable (fun p ↦ Real.exp (t*Y p)) μ := (integrable_const _).mono'
    (hYm.const_mul t).exp.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hUpper p)
  have hE : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  refine ⟨hI,?_⟩
  change mgf Y μ t ≤ Real.exp (b^2*Real.exp 1*t^2)
  by_cases h : |t| * b ≤ 1
  · have hLog := centered_bounded_log_mgf_le hYm hY hMean t
    have hB : (∫ p, (Y p)^2 ∂μ) ≤ b^2 := by
      have hIY : Integrable (fun p ↦ (Y p)^2) μ := (integrable_const (b^2)).mono'
        (hYm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs,abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hY p) 2)
      have hInt := integral_mono hIY (integrable_const (b^2)) (fun p ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hY p) 2)
      simpa only [integral_const,measureReal_univ_eq_one,one_smul] using hInt
    rw [← Real.exp_log (mgf_pos hI)]
    apply Real.exp_le_exp.mpr
    refine hLog.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)) hB
      (integral_nonneg (fun _ ↦ sq_nonneg _)) (by positivity)).trans ?_)
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg t) (Real.exp_nonneg 1)) (sq_nonneg b)]
  · have h' : 1 ≤ |t| * b := (lt_of_not_ge h).le
    have hM : mgf Y μ t ≤ Real.exp (|t| * b) := by
      have hM := integral_mono hI (integrable_const _) hUpper
      simpa only [mgf,integral_const,measureReal_univ_eq_one,one_smul] using hM
    refine hM.trans (Real.exp_le_exp.mpr ?_)
    have hSq : |t| * b ≤ (|t| * b)^2 := by rw [pow_two]; exact le_mul_of_one_le_left (by positivity) h'
    rw [mul_pow,sq_abs] at hSq
    exact hSq.trans (by
      calc
        _ ≤  Real.exp 1*(t^2*b^2) := le_mul_of_one_le_left (by positivity) hE
        _ = _ := by ring)

end FixedMass
