import FixedMass.IndependentCells
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Variance-sensitive exponential bounds for the independent cores in
v9, §5.1. The factor multiplying half the true variance tends to one
when the largest block is small under the tilt. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval

namespace FixedMass

theorem exp_le_one_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 * Real.exp |x| := by
  let F (u : ℝ) := (1 + x * (1 - u)) * Real.exp (x * u)
  let G (u : ℝ) := x ^ 2 * (1 - u) * Real.exp (x * u)
  have hD (u : ℝ) : HasDerivAt F (G u) u := by
    have h₁ := (hasDerivAt_const u (1 : ℝ)).add
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul x)
    have h₂ := ((hasDerivAt_id u).const_mul x).exp
    convert h₁.mul h₂ using 1
    simp only [G, zero_sub, mul_neg, mul_one, zero_add, id_eq]
    ring
  have hGc : Continuous G := by unfold G; fun_prop
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun u _ ↦ hD u) (hGc.intervalIntegrable _ _)
  have hLe : (∫ u in (0 : ℝ)..1, G u) ≤ ∫ u in (0 : ℝ)..1, x ^ 2 * (1 - u) * Real.exp |x| := by
    refine intervalIntegral.integral_mono_on zero_le_one (hGc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ ↦ x ^ 2 * (1 - u) * Real.exp |x|)).intervalIntegrable _ _)
      (fun u hu ↦ ?_)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2))
    calc
      _ ≤ |x * u| := le_abs_self _
      _ ≤ |x| := by rw [abs_mul, abs_of_nonneg hu.1]; exact mul_le_of_le_one_right (abs_nonneg _) hu.2
  rw [hEq] at hLe
  simp only [F, mul_one, sub_self, mul_zero, add_zero, Real.exp_zero, one_mul, sub_zero] at hLe
  have hTri : (∫ u in (0 : ℝ)..1, 1 - u) = (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun u : ℝ ↦ u)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hTri] at hLe
  linarith only [hLe]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centered_bounded_log_mgf_le {X : Ω → ℝ} (hX : Measurable X)
    {B : ℝ} (hBound : ∀ sample, |X sample| ≤ B)
    (hMean : (∫ sample, X sample ∂μ) = 0) (t : ℝ) :
    Real.log (mgf X μ t) ≤ t ^ 2 / 2 * Real.exp (|t| * B) * (∫ sample, X sample ^ 2 ∂μ) := by
  have hInt : Integrable X μ := (integrable_const B).mono' hX.aestronglyMeasurable
    (Eventually.of_forall fun sample ↦ by simpa only [Real.norm_eq_abs] using hBound sample)
  have hSq : Integrable (fun sample ↦ X sample ^ 2) μ :=
    (integrable_const (B ^ 2)).mono' (hX.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun sample ↦ by
        change ‖X sample ^ 2‖ ≤ B ^ 2
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBound sample) 2)
  have hExp : Integrable (fun sample ↦ Real.exp (t * X sample)) μ :=
    (integrable_const (Real.exp (|t| * B))).mono' (hX.const_mul t).exp.aestronglyMeasurable
      (Eventually.of_forall fun sample ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBound sample) (abs_nonneg _)))
  have hPositive : 0 < mgf X μ t := mgf_pos hExp
  let C := t ^ 2 / 2 * Real.exp (|t| * B)
  have hEst (sample : Ω) : Real.exp (t * X sample) ≤ 1 + t * X sample + C * X sample ^ 2 := by
    refine (exp_le_one_add_sq_mul_exp_abs (t * X sample)).trans ?_
    rw [add_le_add_iff_left, abs_mul]
    calc
      _ ≤ (t * X sample) ^ 2 / 2 * Real.exp (|t| * B) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBound sample) (abs_nonneg _))) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hLin : Integrable (fun sample ↦ 1 + t * X sample) μ :=
    (integrable_const (1 : ℝ)).add (hInt.const_mul t)
  have hTail : Integrable (fun sample ↦ C * X sample ^ 2) μ := hSq.const_mul C
  have h := integral_mono hExp (hLin.add hTail) hEst
  change mgf X μ t ≤ ∫ sample, (1 + t * X sample) + C * X sample ^ 2 ∂μ at h
  rw [integral_add hLin hTail, integral_add (integrable_const (1 : ℝ)) (hInt.const_mul t),
    integral_const_mul, integral_const_mul, integral_const, measureReal_univ_eq_one,
    smul_eq_mul, one_mul, hMean, mul_zero, add_zero] at h
  exact (Real.log_le_sub_one_of_pos hPositive).trans (sub_le_iff_le_add.mpr (by simpa only [add_comm] using h))

theorem weighted_independent_cells_log_mgf_le {I : Type*} [Fintype I]
    (X : I → Ω → ℝ) (hInd : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (B w : I → ℝ) (hBound : ∀ i sample, |X i sample| ≤ B i)
    (hMean : ∀ i, (∫ sample, X i sample ∂μ) = 0) (t : ℝ) :
    Real.log (mgf (fun sample ↦ ∑ i, w i * X i sample) μ t) ≤
      ∑ i, (t * w i) ^ 2 / 2 * Real.exp (|t * w i| * B i) * (∫ sample, X i sample ^ 2 ∂μ) := by
  let Z (i : I) (sample : Ω) := w i * X i sample
  have hW : iIndepFun Z μ := hInd.comp (fun i a ↦ w i * a) (fun _ ↦ measurable_const.mul measurable_id)
  have hZ : ∀ i, Measurable (Z i) := fun i ↦ (hMeas i).const_mul _
  have hZmgf (i : I) : mgf (Z i) μ t = mgf (X i) μ (t * w i) := by
    simp only [mgf, Z, mul_assoc]
  have hSum : (fun sample ↦ ∑ i, w i * X i sample) = ∑ i, Z i := by
    funext sample
    simp [Z, Finset.sum_apply]
  rw [hSum, hW.mgf_sum hZ Finset.univ, Real.log_prod Finset.univ _ (fun i _ ↦ ?_)]
  · exact Finset.sum_le_sum (fun i _ ↦ (congrArg Real.log (hZmgf i)).le.trans
      (centered_bounded_log_mgf_le (hMeas i) (hBound i) (hMean i) _))
  · rw [hZmgf]
    apply (mgf_pos ?_).ne'
    refine (integrable_const (Real.exp (|t * w i| * B i))).mono'
      ((hMeas i).const_mul _).exp.aestronglyMeasurable (Eventually.of_forall fun sample ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hBound i sample) (abs_nonneg _)))

theorem weighted_independent_cells_log_mgf_le_of_max {I : Type*} [Fintype I]
    (X : I → Ω → ℝ) (hInd : iIndepFun X μ) (hMeas : ∀ i, Measurable (X i))
    (B w : I → ℝ) (hBound : ∀ i sample, |X i sample| ≤ B i)
    (hMean : ∀ i, (∫ sample, X i sample ∂μ) = 0) (t : ℝ) {δ : ℝ}
    (hMax : ∀ i, |t * w i| * B i ≤ δ) :
    Real.log (mgf (fun sample ↦ ∑ i, w i * X i sample) μ t) ≤
      t ^ 2 / 2 * Real.exp δ * (∑ i, w i ^ 2 * (∫ sample, X i sample ^ 2 ∂μ)) := by
  refine (weighted_independent_cells_log_mgf_le X hInd hMeas B w hBound hMean t).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  calc
    _ ≤ (t * w i) ^ 2 / 2 * Real.exp δ * (∫ sample, X i sample ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hMax i)) (by positivity))
        (integral_nonneg (fun _ ↦ sq_nonneg _))
    _ = _ := by ring

end FixedMass
