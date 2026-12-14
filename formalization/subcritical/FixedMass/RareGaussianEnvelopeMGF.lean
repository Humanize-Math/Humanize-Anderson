import FixedMass.GaussianEnvelopeMoments
import FixedMass.RareSymmetricMGF

/-! A Gaussian envelope tail gives the all-tilt centered MGF needed
for independent marked-cell sums. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem rare_gaussian_envelope_exp_square {X : Ω → ℝ} (hX : Measurable X)
    {M A : ℝ} (hM : 0 < M) (hA : 1 ≤ A)
    (hTail : ∀ u ≥ 1, P {ω | M*u < |X ω|} ≤ ENNReal.ofReal (A*Real.exp (-(u^2)))) :
    Integrable (fun ω => Real.exp ((X ω/M)^2/2)) P ∧
      (∫ ω,Real.exp ((X ω/M)^2/2) ∂P) ≤ 1+A*Real.exp 1 := by
  let F (ω : Ω) := Real.exp ((X ω/M)^2/2)
  have hL := lintegral_gaussian_envelope_exp_le P hX.abs (fun _ => abs_nonneg _) hM hA hTail
  simp only [div_pow,sq_abs] at hL
  have hL' : (∫⁻ ω,ENNReal.ofReal (F ω) ∂P) ≤ ENNReal.ofReal (1+A*Real.exp 1) := by
    simpa only [F,div_pow] using hL
  have hF : Integrable F P := by
    refine ⟨((hX.div_const M).pow_const 2 |>.div_const 2).exp.aestronglyMeasurable,?_⟩
    change (∫⁻ ω,‖F ω‖ₑ ∂P) < ⊤
    have hEq (ω : Ω) : ‖F ω‖ₑ = ENNReal.ofReal (F ω) := Real.enorm_eq_ofReal (Real.exp_pos _).le
    simp_rw [hEq]
    exact hL'.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hF,?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL'
  rw [← ofReal_integral_eq_lintegral_ofReal hF (.of_forall fun _ => (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal (by have := zero_le_one.trans hA; positivity)] at h
  exact h

private theorem rare_even_moment_of_exp_square {X : Ω → ℝ} (hX : Measurable X)
    {M C : ℝ} (hM : 0 < M) (hC : 1 ≤ C)
    (hI : Integrable (fun ω => Real.exp ((X ω/M)^2/2)) P)
    (hInt : (∫ ω,Real.exp ((X ω/M)^2/2) ∂P) ≤ C) (n : ℕ) :
    Integrable (fun ω => |X ω|^(2*n)) P ∧
      (∫ ω,|X ω|^(2*n) ∂P) ≤ (n.factorial : ℝ)*(2*C*M^2)^n := by
  by_cases hn : n = 0
  · subst n
    simp
  let B : ℝ := 2*M^2
  let b : ℝ := (n.factorial : ℝ)*B^n
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hB : 0 < B := by dsimp only [B]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hPt (ω : Ω) : |X ω|^(2*n) ≤ b*Real.exp ((X ω/M)^2/2) := by
    let s := (X ω/M)^2/2
    have hs : 0 ≤ s := by dsimp only [s]; positivity
    have hFact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp s hs n)
    have hS : |X ω|^2 = B*s := by
      rw [sq_abs]
      dsimp only [B,s]
      field_simp [hM.ne']
      ring
    calc
      _ = B^n*s^n := by rw [pow_mul,hS,mul_pow]
      _ ≤ B^n*(Real.exp s*(n.factorial : ℝ)) := mul_le_mul_of_nonneg_left h (pow_nonneg hB.le _)
      _ = _ := by dsimp only [b,s]; ring
  have hPow : Integrable (fun ω => |X ω|^(2*n)) P := (hI.const_mul b).mono'
    (hX.abs.pow_const (2*n)).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hPt ω)
  have hCp : C ≤ C^n := by
    have hN : n = (n-1)+1 := by omega
    calc
      C = C*1 := (mul_one _).symm
      _ ≤ C*C^(n-1) := mul_le_mul_of_nonneg_left (one_le_pow₀ hC) hC₀
      _ = _ := by conv_rhs => rw [hN,pow_succ']
  refine ⟨hPow,?_⟩
  calc
    _ ≤ ∫ ω,b*Real.exp ((X ω/M)^2/2) ∂P := integral_mono hPow (hI.const_mul b) hPt
    _ ≤ b*C := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hInt hb
    _ ≤ b*C^n := mul_le_mul_of_nonneg_left hCp hb
    _ = _ := by dsimp only [b,B]; rw [mul_assoc,← mul_pow]; congr 2; ring

private theorem rare_gaussian_envelope_exp_moments {X : Ω → ℝ} (hX : Measurable X)
    {M : ℝ} (hM : 0 < M) (hI : Integrable (fun ω => Real.exp ((X ω/M)^2/2)) P) :
    Integrable X P ∧ ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) P := by
  constructor
  · apply (hI.const_mul M).mono' hX.aestronglyMeasurable
    refine .of_forall fun ω => ?_
    have hy : 0 ≤ |X ω|/M := div_nonneg (abs_nonneg _) hM.le
    have h : |X ω| / M ≤ 1+((|X ω|/M)^2/2) := by nlinarith only [sq_nonneg (|X ω|/M-1)]
    have hExp := h.trans (by simpa only [add_comm] using Real.add_one_le_exp ((|X ω|/M)^2/2))
    simp only [div_pow,sq_abs] at hExp
    rw [Real.norm_eq_abs,mul_comm M]
    exact (div_le_iff₀ hM).mp (by simpa only [div_pow] using hExp)
  · intro t
    apply (hI.const_mul (Real.exp ((t*M)^2/2))).mono' (hX.const_mul t).exp.aestronglyMeasurable
    refine .of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := sq_nonneg (t*M-X ω/M)
    have hEq : t*M*(X ω/M) = t*X ω := by field_simp [hM.ne']; ring
    nlinarith only [h,hEq]

theorem hasSubgaussianMGF_centered_of_gaussian_envelope_tail {X : Ω → ℝ} (hX : Measurable X)
    {M A : ℝ} (hM : 0 < M) (hA : 1 ≤ A)
    (hTail : ∀ u ≥ 1, P {ω | M*u < |X ω|} ≤ ENNReal.ofReal (A*Real.exp (-(u^2)))) :
    HasSubgaussianMGF (fun ω => X ω-(∫ x,X x ∂P)) ((16*M^2*(1+2*A*Real.exp 1)).toNNReal) P := by
  let D (p : Ω × Ω) := X p.1-X p.2
  have hD : Measurable D := (hX.comp measurable_fst).sub (hX.comp measurable_snd)
  have hTailD (u : ℝ) (hu : 1 ≤ u) : (P.prod P) {p | (2*M)*u < |D p|} ≤
      ENNReal.ofReal ((2*A)*Real.exp (-(u^2))) := by
    let E := {ω | M*u < |X ω|}
    have hSub : {p | (2*M)*u < |D p|} ⊆ (E ×ˢ univ) ∪ (univ ×ˢ E) := by
      intro p hp
      by_contra hn
      have h₁ : |X p.1| ≤ M*u := le_of_not_gt (fun h => hn (.inl ⟨h,mem_univ _⟩))
      have h₂ : |X p.2| ≤ M*u := le_of_not_gt (fun h => hn (.inr ⟨mem_univ _,h⟩))
      have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
      change (2*M)*u < |X p.1-X p.2| at hp
      linarith only [h,hp]
    refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
    rw [Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,one_mul]
    refine (add_le_add (hTail u hu) (hTail u hu)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by have := zero_le_one.trans hA; positivity)
      (by have := zero_le_one.trans hA; positivity)]
    congr 1
    ring
  obtain ⟨hDInt,hDB⟩ := rare_gaussian_envelope_exp_square hD (M := 2*M) (A := 2*A)
    (by positivity) (by linarith only [hA]) hTailD
  obtain ⟨hI,hExp⟩ := rare_gaussian_envelope_exp_moments hX hM
    (rare_gaussian_envelope_exp_square hX hM hA hTail).1
  let σ : ℝ := 2*(1+(2*A)*Real.exp 1)*(2*M)^2
  have hσ : 0 ≤ σ := by dsimp only [σ]; have := zero_le_one.trans hA; positivity
  have hMom (n : ℕ) : Integrable (fun p : Ω × Ω => |D p|^(2*n)) (P.prod P) ∧
      (∫ p : Ω × Ω,|D p|^(2*n) ∂(P.prod P)) ≤ (n.factorial : ℝ)*σ^n :=
    rare_even_moment_of_exp_square hD (by positivity)
      (le_add_of_nonneg_right (by have := zero_le_one.trans hA; positivity)) hDInt hDB n
  have hG := hasSubgaussianMGF_centered_of_difference_even_moments hX hI hExp hσ
    (fun n => (hMom n).1) (fun n => (hMom n).2)
  convert hG using 1
  congr 1
  dsimp only [σ]
  ring

end FixedMass
