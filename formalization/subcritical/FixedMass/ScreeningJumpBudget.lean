import FixedMass.ScreeningJumpFlow
import FixedMass.PhysicalInverseLocalMultiplication
import PAM4D.BoundedKernelHilbertSchmidt

/-! The cell-to-global estimate for the mean derivative on an inserted
screening interval, v9, §9.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem real_inner_boundedTorusMultiplication {a : UnitTorus → ℝ} {d : ℝ}
    (ha : AEStronglyMeasurable (fun x ↦ (a x : ℂ)) volume)
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖(a x : ℂ)‖ ≤ d) (u : UnitTorusL2) :
    (⟪u, boundedTorusMultiplication ha hBound u⟫_ℂ).re = ∫ x, a x * ‖u x‖ ^ 2 := by
  let A := boundedTorusMultiplication ha hBound
  have h := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u (A u))
  rw [L2.inner_def]
  change Complex.reCLM (∫ x, ⟪u x, A u x⟫_ℂ) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards [boundedTorusMultiplication_coe ha hBound u] with x hx
  change (⟪u x, A u x⟫_ℂ).re = _
  rw [hx, RCLike.inner_apply]
  change (((a x : ℂ) * u x) * conj (u x)).re = _
  rw [mul_assoc, mul_comm (u x) (conj (u x)), ← Complex.normSq_eq_conj_mul_self, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero, Complex.sq_norm]

private theorem integrable_screeningEnergy {a : UnitTorus → ℝ} {d : ℝ}
    (ha : Measurable a) (hA : ∀ x, a x ∈ Icc 0 d) (u : UnitTorusL2) :
    Integrable (fun x ↦ a x * ‖u x‖ ^ 2) := by
  have h := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  refine (h.const_mul d).mono' (ha.aestronglyMeasurable.mul h.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hA x).1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hA x).2 (sq_nonneg _)

set_option maxHeartbeats 650000 in
theorem expected_screeningEnergy_le_cover {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {d B : ℝ} (hd : 0 ≤ d)
    (Q : I → Set UnitTorus) (hQ : ∀ i, MeasurableSet (Q i)) (hCover : ∀ x, ∃ i, x ∈ Q i)
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (a : Ω → UnitTorus → ℝ)
    (ha : ∀ ω, Measurable (a ω)) (hA : ∀ ω x, a ω x ∈ Icc 0 d) (u : Ω → UnitTorusL2)
    (hSupp : ∀ i ω, ω ∉ E i → ∀ x ∈ Q i, a ω x = 0)
    (hEnergy : ∀ ω i, (∫ x in Q i, ‖u ω x‖ ^ 2) ≤ B ^ 2)
    (hMeas : AEStronglyMeasurable (fun ω ↦ ∫ x, a ω x * ‖u ω x‖ ^ 2) P) :
    |∫ ω, (∫ x, a ω x * ‖u ω x‖ ^ 2) ∂P| ≤ d * B ^ 2 * ∑ i, P.real (E i) := by
  classical
  let F (ω : Ω) (x : UnitTorus) := a ω x * ‖u ω x‖ ^ 2
  let G (i : I) := (E i).indicator (fun _ : Ω ↦ d * B ^ 2)
  have hFn (ω : Ω) (x : UnitTorus) : 0 ≤ F ω x := mul_nonneg (hA ω x).1 (sq_nonneg _)
  have hFi (ω : Ω) : Integrable (F ω) := integrable_screeningEnergy (ha ω) (hA ω) (u ω)
  have hGi (i : I) : Integrable (G i) P := (integrable_const _).indicator (hE i)
  have hCell (ω : Ω) (i : I) : (∫ x in Q i, F ω x) ≤ G i ω := by
    by_cases h : ω ∈ E i
    · rw [show G i ω = d * B ^ 2 from indicator_of_mem h _]
      have hU := (Lp.memLp (u ω)).integrable_norm_pow (p := 2) (by decide)
      calc
        _ ≤ ∫ x in Q i, d * ‖u ω x‖ ^ 2 := by
          refine integral_mono_ae (hFi ω).integrableOn (hU.const_mul d).integrableOn
            (Eventually.of_forall fun x ↦ ?_)
          exact mul_le_mul_of_nonneg_right (hA ω x).2 (sq_nonneg _)
        _ = d * (∫ x in Q i, ‖u ω x‖ ^ 2) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hEnergy ω i) hd
    · rw [show G i ω = 0 from indicator_of_not_mem h _]
      refine le_of_eq (setIntegral_eq_zero_of_forall_eq_zero (fun x hx ↦ ?_))
      change a ω x * ‖u ω x‖ ^ 2 = 0
      rw [hSupp i ω h x hx, zero_mul]
  have hTotal (ω : Ω) : (∫ x, F ω x) ≤ ∑ i, G i ω := by
    calc
      _ ≤ ∫ x, ∑ i, (Q i).indicator (F ω) x := by
        refine integral_mono (hFi ω) (integrable_finset_sum _ (fun i _ ↦ (hFi ω).indicator (hQ i))) ?_
        intro x
        obtain ⟨i, hi⟩ := hCover x
        have hSum := Finset.single_le_sum (f := fun j ↦ (Q j).indicator (F ω) x)
          (fun j _ ↦ indicator_nonneg (fun _ _ ↦ hFn ω _) _) (Finset.mem_univ i)
        simpa only [indicator_of_mem hi] using hSum
      _ = ∑ i, ∫ x in Q i, F ω x := by
        rw [integral_finset_sum _ (fun i _ ↦ (hFi ω).indicator (hQ i))]
        simp only [integral_indicator (hQ _)]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hCell ω i
  have hNonneg (ω : Ω) : 0 ≤ ∫ x, F ω x := integral_nonneg (hFn ω)
  have hS : Integrable (fun ω ↦ ∑ i, G i ω) P := integrable_finset_sum _ (fun i _ ↦ hGi i)
  have hI : Integrable (fun ω ↦ ∫ x, F ω x) P := hS.mono' hMeas <|
    Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hNonneg ω)]; exact hTotal ω
  change |∫ ω, (∫ x, F ω x) ∂P| ≤ _
  rw [abs_of_nonneg (integral_nonneg hNonneg)]
  calc
    _ ≤ ∫ ω, ∑ i, G i ω ∂P := integral_mono hI hS hTotal
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ ↦ hGi i), Finset.mul_sum]
      simp only [G, integral_indicator_const _ (hE _), smul_eq_mul, mul_comm (d * B ^ 2)]

theorem norm_screening_mean_derivative_le_cover {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsFiniteMeasure P] {r v C : ℝ} (hr : 0 < r)
    (Q : I → Set UnitTorus) (hQ : ∀ i, MeasurableSet (Q i)) (hCover : ∀ x, ∃ i, x ∈ Q i)
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet (E i)) (a : Ω → UnitTorus → ℝ)
    (ha : ∀ ω, Measurable (a ω)) (hA : ∀ ω x, a ω x ∈ Icc 0 (2 * r⁻¹ ^ 2))
    (u : Ω → UnitTorusL2) (hSupp : ∀ i ω, ω ∉ E i → ∀ x ∈ Q i, a ω x = 0)
    (hEnergy : ∀ ω i, (∫ x in Q i, ‖u ω x‖ ^ 2) ≤ (C * r ^ 2) ^ 2)
    (hMeas : AEStronglyMeasurable (fun ω ↦ ∫ x, a ω x * ‖u ω x‖ ^ 2) P)
    (mean : ℝ → ℝ)
    (hDeriv : HasDerivAt mean (-(r ^ 2 * ∫ ω, (∫ x, a ω x * ‖u ω x‖ ^ 2) ∂P)) v) :
    |deriv mean v| ≤ 2 * C ^ 2 * r ^ 4 * ∑ i, P.real (E i) := by
  have h := expected_screeningEnergy_le_cover P (d := 2 * r⁻¹ ^ 2) (B := C * r ^ 2)
    (by positivity) Q hQ hCover E hE a ha hA u hSupp hEnergy hMeas
  rw [hDeriv.deriv, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq ?_
  have hrInv : r ^ 2 * r⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  calc
    _ = (r ^ 2 * r⁻¹ ^ 2) * (2 * C ^ 2 * r ^ 4 * ∑ i, P.real (E i)) := by ring
    _ = _ := by rw [hrInv, one_mul]

end FixedMass
