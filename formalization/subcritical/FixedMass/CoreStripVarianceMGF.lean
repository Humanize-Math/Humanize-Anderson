import FixedMass.DependentLogMGF
import FixedMass.IndependentVarianceMGF
import Mathlib.Probability.Variance

/-! The leading variance coefficient in the §5.1 interior, strip and
small centered error decomposition. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_exp_mul_of_bound (X : Ω → ℝ) (hX : Measurable X)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  refine (integrable_const (Real.exp (|t| * B))).mono' (hX.const_mul t).exp.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self (t * X ω)).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _))

private theorem variance_sum_centered_bounded {I : Type*} [Fintype I] (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ) {B : I → ℝ}
    (hB : ∀ i ω, |X i ω| ≤ B i) (hMean : ∀ i, (∫ ω, X i ω ∂μ) = 0) :
    variance (fun ω ↦ ∑ i, X i ω) μ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
  have hSum : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    simp only [Finset.sum_apply]
  have hMem (i : I) : MemLp (X i) 2 μ :=
    MemLp.of_bound (hX i).aestronglyMeasurable (B i)
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hB i ω)
  rw [hSum, IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hMem i)
    (fun _ _ _ _ hij ↦ hInd.indepFun hij)]
  exact Finset.sum_congr rfl fun i _ ↦
    variance_of_integral_eq_zero (hX i).aemeasurable (hMean i)

/-- The interior variance carries its exact leading factor. The boundary
families can be dependent across colours, and the error can depend on
every interior and strip variable. -/
theorem log_mgf_core_strip_decomposition_le
    {I C : Type*} [Fintype I] [Fintype C] [Nonempty C] {J : C → Type*} [∀ c, Fintype (J c)]
    (X : I → Ω → ℝ) (Y : ∀ c, J c → Ω → ℝ) (E : Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ c j, Measurable (Y c j)) (hE : Measurable E)
    (hIndX : iIndepFun X μ) (hIndY : ∀ c, iIndepFun (Y c) μ)
    (MX : I → ℝ) (MY : ∀ c, J c → ℝ) (ME : ℝ)
    (hMX : ∀ i ω, |X i ω| ≤ MX i) (hMY : ∀ c j ω, |Y c j ω| ≤ MY c j)
    (hME : ∀ ω, |E ω| ≤ ME)
    (hMeanX : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hMeanY : ∀ c j, (∫ ω, Y c j ω ∂μ) = 0) (hMeanE : (∫ ω, E ω ∂μ) = 0)
    (u : ℝ) {h δ : ℝ} (hh : 2 < h)
    (hTiltX : ∀ i, |(1 - 2 / h)⁻¹ * u| * MX i ≤ δ)
    (hTiltY : ∀ c j, |((Fintype.card C : ℝ) * (h * u))| * MY c j ≤ δ)
    (hTiltE : |h * u| * ME ≤ δ) :
    let T (ω : Ω) := ∑ i, X i ω
    let B (ω : Ω) := ∑ c, ∑ j, Y c j ω
    Real.log (mgf (fun ω ↦ T ω + B ω + E ω) μ u) ≤
      u ^ 2 / 2 * Real.exp δ * ((1 - 2 / h)⁻¹ * variance T μ +
        ((Fintype.card C : ℝ) * h) * (∑ c, ∑ j, ∫ ω, Y c j ω ^ 2 ∂μ) +
        h * ME ^ 2) := by
  intro T B
  let a := 1 - 2 / h
  let n : ℝ := Fintype.card C
  let S (c : C) (ω : Ω) := ∑ j, Y c j ω
  let v (c : C) := ∑ j, ∫ ω, Y c j ω ^ 2 ∂μ
  have h₀ : 0 < h := by linarith
  have ha : 0 < a := sub_pos.mpr ((div_lt_iff₀ h₀).2 (by simpa using hh))
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos (α := C))
  have hT : Measurable T := Finset.measurable_sum _ fun i _ ↦ hX i
  have hS (c : C) : Measurable (S c) := Finset.measurable_sum _ fun j _ ↦ hY c j
  have hB : Measurable B := Finset.measurable_sum _ fun c _ ↦ hS c
  have hBT (ω : Ω) : |T ω| ≤ ∑ i, MX i :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hMX i ω)
  have hBS (c : C) (ω : Ω) : |S c ω| ≤ ∑ j, MY c j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hMY c i ω)
  have hBB (ω : Ω) : |B ω| ≤ ∑ c, ∑ j, MY c j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hBS i ω)
  have hCore : Real.log (mgf T μ (a⁻¹ * u)) ≤
      (a⁻¹ * u) ^ 2 / 2 * Real.exp δ * variance T μ := by
    rw [variance_sum_centered_bounded X hX hIndX hMX hMeanX]
    simpa only [T, a, one_mul, mul_one, one_pow] using
      weighted_independent_cells_log_mgf_le_of_max X hIndX hX MX (fun _ ↦ 1) hMX hMeanX
        (a⁻¹ * u) (δ := δ) (fun i ↦ by simpa only [mul_one] using hTiltX i)
  have hStrip (c : C) : Real.log (mgf (S c) μ (n * (h * u))) ≤
      (n * (h * u)) ^ 2 / 2 * Real.exp δ * v c := by
    simpa only [S, v, one_mul, mul_one, one_pow] using
      weighted_independent_cells_log_mgf_le_of_max (Y c) (hIndY c) (hY c) (MY c) (fun _ ↦ 1)
        (hMY c) (hMeanY c) (n * (h * u)) (δ := δ) (fun j ↦ by simpa only [mul_one] using hTiltY c j)
  have hAllStrips : Real.log (mgf B μ (h * u)) ≤
      ((n * (h * u)) ^ 2 / 2 * Real.exp δ * ∑ c, v c) / n := by
    refine (log_mgf_sum_le_equal_weights S hS (h * u)
      (fun c ↦ integrable_exp_mul_of_bound (S c) (hS c) (hBS c) _)).trans ?_
    apply div_le_div_of_nonneg_right _ hn.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ ↦ hStrip c
  have hE2 : (∫ ω, E ω ^ 2 ∂μ) ≤ ME ^ 2 := by
    have hPoint (ω : Ω) : E ω ^ 2 ≤ ME ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hME ω) 2
    have hInt : Integrable (fun ω ↦ E ω ^ 2) μ :=
      (integrable_const (ME ^ 2)).mono' (hE.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPoint ω)
    simpa using integral_mono hInt (integrable_const (ME ^ 2)) hPoint
  have hSmall : Real.log (mgf E μ (h * u)) ≤ (h * u) ^ 2 / 2 * Real.exp δ * ME ^ 2 :=
    (centered_bounded_log_mgf_le hE hME hMeanE (h * u)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTiltE) (by positivity))
        hE2 (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
  refine (log_mgf_core_strip_error hT hB hE u hh
    (integrable_exp_mul_of_bound T hT hBT _) (integrable_exp_mul_of_bound B hB hBB _)
    (integrable_exp_mul_of_bound E hE hME _)).trans ?_
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hCore ha.le)
    (mul_le_mul_of_nonneg_left hAllStrips (inv_nonneg.mpr h₀.le)))
    (mul_le_mul_of_nonneg_left hSmall (inv_nonneg.mpr h₀.le))).trans_eq ?_
  change a * _ + h⁻¹ * _ + h⁻¹ * _ = u ^ 2 / 2 * Real.exp δ *
    (a⁻¹ * variance T μ + (n * h) * (∑ c, v c) + h * ME ^ 2)
  field_simp [ha.ne', h₀.ne', hn.ne']
  ring

end FixedMass
