import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.Basic

/-! The finite Hölder combination of logarithmic moment bounds used
for the interiors, boundary strips and truncation error in §5.1. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem log_mgf_sum_le_weighted {I : Type*} [Fintype I] (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (w : I → ℝ) (hw : ∀ i, 0 < w i) (hSum : ∑ i, w i = 1)
    (t : ℝ) (hInt : ∀ i, Integrable (fun sample ↦ Real.exp (t / w i * X i sample)) μ) :
    Real.log (mgf (fun sample ↦ ∑ i, X i sample) μ t) ≤
      ∑ i, w i * Real.log (mgf (X i) μ (t / w i)) := by
  let Z (i : I) := mgf (X i) μ (t / w i)
  have hZ (i : I) : 0 < Z i := mgf_pos (hInt i)
  let c := ∑ i, w i * Real.log (Z i)
  let Y (i : I) (sample : Ω) := t / w i * X i sample - Real.log (Z i)
  have hYeq (i : I) (sample : Ω) :
      Real.exp (Y i sample) = Real.exp (t / w i * X i sample) / Z i := by
    rw [show Y i sample = _ by rfl, Real.exp_sub, Real.exp_log (hZ i)]
  have hYint (i : I) : Integrable (fun sample ↦ Real.exp (Y i sample)) μ := by
    simp_rw [hYeq, div_eq_mul_inv]
    exact (hInt i).mul_const _
  have hYmean (i : I) : (∫ sample, Real.exp (Y i sample) ∂μ) = 1 := by
    simp_rw [hYeq]
    rw [integral_div]
    exact div_self (hZ i).ne'
  let F (sample : Ω) := Real.exp (t * (∑ i, X i sample) - c)
  let G (sample : Ω) := ∑ i, w i * Real.exp (Y i sample)
  have hFs (sample : Ω) : ∑ i, w i * Y i sample = t * (∑ i, X i sample) - c := by
    simp only [Y, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, c]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hw i).ne']
  have hFG (sample : Ω) : F sample ≤ G sample := by
    have h := convexOn_exp.map_sum_le (t := (Finset.univ : Finset I))
      (w := w) (p := fun i ↦ Y i sample) (fun i _ ↦ (hw i).le) hSum (fun _ _ ↦ mem_univ _)
    simpa only [smul_eq_mul, hFs] using h
  have hGint : Integrable G μ := integrable_finset_sum _ (fun i _ ↦ (hYint i).const_mul (w i))
  have hGmean : (∫ sample, G sample ∂μ) = 1 := by
    simp_rw [G, integral_finset_sum _ (fun i _ ↦ (hYint i).const_mul (w i)),
      integral_const_mul, hYmean, mul_one, hSum]
  have hFm : Measurable F := (((Finset.measurable_sum _ fun i _ ↦ hX i).const_mul t).sub_const c).exp
  have hFint := hGint.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun sample ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hFG sample)
  have h := (integral_mono hFint hGint hFG).trans_eq hGmean
  change (∫ sample, Real.exp (t * (∑ i, X i sample) - c) ∂μ) ≤ 1 at h
  simp_rw [Real.exp_sub] at h
  rw [integral_div] at h
  have hM : mgf (fun sample ↦ ∑ i, X i sample) μ t ≤ Real.exp c := by
    have h' := (div_le_iff₀ (Real.exp_pos c)).mp h
    simpa only [mgf, one_mul] using h'
  have hInt' : Integrable (fun sample ↦ Real.exp (t * (∑ i, X i sample))) μ := by
    convert hFint.mul_const (Real.exp c) using 1
    ext sample
    dsimp only [F]
    rw [Real.exp_sub, div_mul_cancel₀ _ (Real.exp_pos c).ne']
  calc
    _ ≤ Real.log (Real.exp c) := Real.log_le_log (mgf_pos hInt') hM
    _ = _ := Real.log_exp c

theorem log_mgf_sum_le_equal_weights {I : Type*} [Fintype I] [Nonempty I]
    (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (t : ℝ)
    (hInt : ∀ i, Integrable (fun sample ↦ Real.exp ((Fintype.card I * t) * X i sample)) μ) :
    Real.log (mgf (fun sample ↦ ∑ i, X i sample) μ t) ≤
      (∑ i, Real.log (mgf (X i) μ (Fintype.card I * t))) / Fintype.card I := by
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast (Fintype.card_pos (α := I))
  have hArg : t / k⁻¹ = k * t := by rw [div_inv_eq_mul, mul_comm]
  have hW : (∑ _i : I, k⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk.ne'
  have h := log_mgf_sum_le_weighted X hX (fun _ ↦ k⁻¹) (fun _ ↦ inv_pos.mpr hk) hW t
    (fun i ↦ by simpa only [hArg] using hInt i)
  change _ ≤ (∑ i, Real.log (mgf (X i) μ (k * t))) / k
  rw [div_eq_mul_inv, mul_comm _ k⁻¹, Finset.mul_sum]
  simpa only [hArg] using h

theorem log_mgf_core_strip_error {T B E : Ω → ℝ} (hT : Measurable T) (hB : Measurable B)
    (hE : Measurable E) (t : ℝ) {h : ℝ} (hh : 2 < h)
    (hTI : Integrable (fun sample ↦ Real.exp (((1 - 2 / h)⁻¹ * t) * T sample)) μ)
    (hBI : Integrable (fun sample ↦ Real.exp ((h * t) * B sample)) μ)
    (hEI : Integrable (fun sample ↦ Real.exp ((h * t) * E sample)) μ) :
    Real.log (mgf (fun sample ↦ T sample + B sample + E sample) μ t) ≤
      (1 - 2 / h) * Real.log (mgf T μ ((1 - 2 / h)⁻¹ * t)) +
        h⁻¹ * Real.log (mgf B μ (h * t)) + h⁻¹ * Real.log (mgf E μ (h * t)) := by
  let W (i : Fin 3) : ℝ := ![1 - 2 / h, h⁻¹, h⁻¹] i
  let X (i : Fin 3) : Ω → ℝ := ![T, B, E] i
  have hW0 : W 0 = 1 - 2 / h := rfl
  have hW1 : W 1 = h⁻¹ := rfl
  have hW2 : W 2 = h⁻¹ := rfl
  have hX0 : X 0 = T := rfl
  have hX1 : X 1 = B := rfl
  have hX2 : X 2 = E := rfl
  have hh0 : 0 < h := by linarith
  have hP : 0 < 1 - 2 / h := sub_pos.mpr ((div_lt_iff₀ hh0).2 (by simpa using hh))
  have hMeas (i : Fin 3) : Measurable (X i) := by
    fin_cases i <;> first | exact hT | exact hB | exact hE
  have hW (i : Fin 3) : 0 < W i := by
    fin_cases i <;> first | exact hP | exact inv_pos.mpr hh0
  have hWsum : ∑ i, W i = 1 := by
    simp only [Fin.sum_univ_three, hW0, hW1, hW2]
    rw [div_eq_mul_inv]
    ring
  have hTI' : Integrable (fun sample ↦ Real.exp ((t / (1 - 2 / h)) * T sample)) μ := by
    simpa only [div_eq_mul_inv, mul_comm t] using hTI
  have hBI' : Integrable (fun sample ↦ Real.exp ((t / h⁻¹) * B sample)) μ := by
    simpa only [div_inv_eq_mul, mul_comm t] using hBI
  have hEI' : Integrable (fun sample ↦ Real.exp ((t / h⁻¹) * E sample)) μ := by
    simpa only [div_inv_eq_mul, mul_comm t] using hEI
  have hInt (i : Fin 3) : Integrable (fun sample ↦ Real.exp (t / W i * X i sample)) μ := by
    fin_cases i <;> first | exact hTI' | exact hBI' | exact hEI'
  have hBound := log_mgf_sum_le_weighted X hMeas W hW hWsum t hInt
  simpa only [Fin.sum_univ_three, hW0, hW1, hW2, hX0, hX1, hX2,
    div_inv_eq_mul, div_eq_mul_inv, inv_inv, mul_comm t, add_assoc] using hBound

end FixedMass
