import FixedMass.IndependentCells
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The even factorial moments used in the marked-kernel selection give
the bound on the moment generating function at all real tilts. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem rare_integral_cosh_le_of_even_moments {X : Ω → ℝ} (hX : Measurable X)
    {a : ℝ} (ha : 0 ≤ a)
    (hPow : ∀ n : ℕ, Integrable (fun ω => |X ω|^(2*n)) P)
    (hMom : ∀ n : ℕ, (∫ ω,|X ω|^(2*n) ∂P) ≤ (n.factorial : ℝ)*a^n)
    (t : ℝ) :
    Integrable (fun ω => Real.cosh (t*X ω)) P ∧
      (∫ ω,Real.cosh (t*X ω) ∂P) ≤ Real.exp (a*t^2) := by
  let F (n : ℕ) (ω : Ω) : ℝ := (t*X ω)^(2*n)/((2*n).factorial : ℝ)
  let B (n : ℕ) : ℝ := (a*t^2)^n/(n.factorial : ℝ)
  have hF₀ (n ω) : 0 ≤ F n ω := by dsimp [F]; rw [pow_mul]; positivity
  have hFF (n : ℕ) (ω : Ω) : F n ω =
      (t^2)^n/((2*n).factorial : ℝ)*|X ω|^(2*n) := by
    change (t*X ω)^(2*n)/((2*n).factorial : ℝ) = _
    have hx : |X ω|^(2*n) = (X ω)^(2*n) := by simp only [pow_mul,sq_abs]
    rw [mul_pow,hx,pow_mul t 2 n]
    ring
  have hF (n : ℕ) : Integrable (F n) P := by
    change Integrable (fun ω => F n ω) P
    simp_rw [hFF]
    exact (hPow n).const_mul _
  have hB (n : ℕ) : (∫ ω,‖F n ω‖ ∂P) ≤ B n := by
    simp_rw [Real.norm_of_nonneg (hF₀ n _),hFF,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hMom n) (by positivity)).trans ?_
    have hFactN : n.factorial*n.factorial ≤ (2*n).factorial := by
      rw [two_mul]
      exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    have hFact : (n.factorial : ℝ)*(n.factorial : ℝ) ≤ ((2*n).factorial : ℝ) := by
      exact_mod_cast hFactN
    have hN (m : ℕ) : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    simp only [B,mul_pow]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (hN _) (hN _)]
    have h := mul_le_mul_of_nonneg_right hFact (show 0 ≤ a^n*(t^2)^n by positivity)
    nlinarith only [h]
  have hSeries : HasSum B (Real.exp (a*t^2)) := by
    simpa only [B,Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (a*t^2)
  have hSum : Summable (fun n => ∫ ω,‖F n ω‖ ∂P) :=
    hSeries.summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hB
  have hEq (ω : Ω) : Real.cosh (t*X ω) = ∑' n, F n ω := Real.cosh_eq_tsum _
  have hNormEq (ω : Ω) : ‖Real.cosh (t*X ω)‖ₑ = ∑' n,‖F n ω‖ₑ := by
    have hSummable : Summable (fun n => F n ω) := (Real.hasSum_cosh (t*X ω)).summable
    rw [Real.enorm_eq_ofReal (Real.cosh_pos _).le,hEq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => hF₀ n ω) hSummable]
    congr 1
    funext n
    rw [Real.enorm_eq_ofReal (hF₀ n ω)]
  have hInt : Integrable (fun ω => Real.cosh (t*X ω)) P := by
    refine ⟨(Real.continuous_cosh.measurable.comp (hX.const_mul t)).aestronglyMeasurable,?_⟩
    change (∫⁻ ω,‖Real.cosh (t*X ω)‖ₑ ∂P) < ⊤
    simp_rw [hNormEq]
    rw [lintegral_tsum (fun n => (hF n).aestronglyMeasurable.enorm)]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hF _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hSum]
    exact ENNReal.ofReal_lt_top
  refine ⟨hInt,?_⟩
  simp_rw [hEq]
  rw [← integral_tsum_of_summable_integral_norm hF hSum,← hSeries.tsum_eq]
  refine (hasSum_integral_of_summable_integral_norm hF hSum).summable.tsum_le_tsum ?_ hSeries.summable
  intro n
  calc
    (∫ ω,F n ω ∂P) ≤ ‖∫ ω,F n ω ∂P‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := (norm_integral_le_integral_norm _).trans (hB n)

/-- In the application, the law is symmetric because the variable is
the difference of the original observable and an independent copy. -/
theorem hasSubgaussianMGF_of_symm_even_moments {X : Ω → ℝ} (hX : Measurable X)
    {a : ℝ} (ha : 0 ≤ a)
    (hPow : ∀ n : ℕ, Integrable (fun ω => |X ω|^(2*n)) P)
    (hMom : ∀ n : ℕ, (∫ ω,|X ω|^(2*n) ∂P) ≤ (n.factorial : ℝ)*a^n)
    (hSym : ∀ t : ℝ, mgf X P (-t) = mgf X P t) :
    HasSubgaussianMGF X ((2*a).toNNReal) P := by
  have hCosh (t : ℝ) := rare_integral_cosh_le_of_even_moments hX ha hPow hMom t
  have hExp (t : ℝ) : Integrable (fun ω => Real.exp (t*X ω)) P := by
    refine ((hCosh t).1.const_mul 2).mono' ((hX.const_mul t).exp.aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.cosh_eq]
    linarith only [Real.exp_pos (-(t*X ω))]
  refine ⟨hExp,fun t => ?_⟩
  have hEq : (∫ ω,Real.cosh (t*X ω) ∂P) = mgf X P t := by
    have hPoint (ω : Ω) : Real.cosh (t*X ω) =
        (1/2 : ℝ)*(Real.exp (t*X ω)+Real.exp ((-t)*X ω)) := by
      rw [Real.cosh_eq,neg_mul]
      ring
    simp_rw [hPoint]
    rw [integral_const_mul,integral_add (hExp t) (hExp (-t))]
    change 1/2*(mgf X P t+mgf X P (-t)) = mgf X P t
    rw [hSym]
    ring
  rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) ha),← hEq]
  exact (hCosh t).2.trans_eq (by congr 1; ring)

/-- Symmetrization transfers the even moment bound on two independent
copies to the centered variable itself. -/
theorem hasSubgaussianMGF_centered_of_difference_even_moments [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hI : Integrable X P)
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp (t*X ω)) P)
    {a : ℝ} (ha : 0 ≤ a)
    (hPow : ∀ n : ℕ, Integrable (fun p : Ω × Ω => |X p.1-X p.2|^(2*n)) (P.prod P))
    (hMom : ∀ n : ℕ, (∫ p : Ω × Ω,|X p.1-X p.2|^(2*n) ∂(P.prod P)) ≤ (n.factorial : ℝ)*a^n) :
    HasSubgaussianMGF (fun ω => X ω-(∫ x,X x ∂P)) ((2*a).toNNReal) P := by
  let Z (p : Ω × Ω) := X p.1-X p.2
  let m := ∫ x,X x ∂P
  have hProd (t : ℝ) : mgf Z (P.prod P) t = mgf X P t*mgf X P (-t) := by
    rw [mgf,mgf,mgf,← integral_prod_mul (fun x => Real.exp (t*X x)) (fun y => Real.exp ((-t)*X y))]
    apply integral_congr_ae
    refine .of_forall fun p => ?_
    change Real.exp (t*(X p.1-X p.2)) = Real.exp (t*X p.1)*Real.exp ((-t)*X p.2)
    rw [← Real.exp_add]
    congr 1
    ring
  have hSym (t : ℝ) : mgf Z (P.prod P) (-t) = mgf Z (P.prod P) t := by
    rw [hProd,hProd,neg_neg,mul_comm]
  have hG := hasSubgaussianMGF_of_symm_even_moments ((hX.comp measurable_fst).sub (hX.comp measurable_snd))
    ha hPow hMom hSym
  have hPoint (t : ℝ) (ω : Ω) : Real.exp (t*(X ω-m)) = Real.exp ((-t)*m)*Real.exp (t*X ω) := by
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨fun t => ((hExp t).const_mul _).congr (.of_forall fun ω => (hPoint t ω).symm),fun t => ?_⟩
  have hJ : Real.exp ((-t)*m) ≤ mgf X P (-t) := by
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (.of_forall fun _ => mem_univ _) (hI.const_mul (-t)) (hExp (-t))
    simpa only [m,mgf,integral_const_mul] using h
  have hNonneg : 0 ≤ mgf X P t := integral_nonneg fun _ => (Real.exp_pos _).le
  calc
    mgf (fun ω => X ω-m) P t = Real.exp ((-t)*m)*mgf X P t := by
      rw [mgf]
      simp_rw [hPoint]
      rw [integral_const_mul,mgf]
    _ ≤ mgf X P (-t)*mgf X P t := mul_le_mul_of_nonneg_right hJ hNonneg
    _ = mgf Z (P.prod P) t := by rw [hProd,mul_comm]
    _ ≤ _ := hG.mgf_le t

end FixedMass
