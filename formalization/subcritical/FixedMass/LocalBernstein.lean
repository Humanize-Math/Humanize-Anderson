import FixedMass.IndependentVarianceMGF

/-! The truncated-tilt Bernstein step for the centered excess in
v9, §5.2. Independence is only needed within a color class. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem absolute_tail_of_local_mgf [IsFiniteMeasure μ] {X : Ω → ℝ} {v b a : ℝ}
    (hv : 0 ≤ v) (hb : 0 < b) (ha : 0 < a)
    (hInt : ∀ t, |t| ≤ b → Integrable (fun sample ↦ Real.exp (t * X sample)) μ)
    (hMgf : ∀ t, |t| ≤ b → mgf X μ t ≤ Real.exp (v * t ^ 2 / 2)) :
    μ.real {sample | 2 * (Real.sqrt (v * a) + a / b) ≤ |X sample|} ≤ 2 * Real.exp (-a) := by
  let d := Real.sqrt (v * a) + a / b
  let t := a / d
  have hS : 0 ≤ Real.sqrt (v * a) := Real.sqrt_nonneg _
  have hd : 0 < d := add_pos_of_nonneg_of_pos hS (div_pos ha hb)
  have ht : 0 < t := div_pos ha hd
  have htb : t ≤ b := by
    apply (div_le_iff₀ hd).mpr
    have hdlo : a / b ≤ d := le_add_of_nonneg_left hS
    calc
      a = b * (a / b) := by rw [mul_comm b, div_mul_cancel₀ _ hb.ne']
      _ ≤ b * d := mul_le_mul_of_nonneg_left hdlo hb.le
  have htMul : t * d = a := div_mul_cancel₀ _ hd.ne'
  have hS₀ : Real.sqrt (v * a) ≤ d := le_add_of_nonneg_right (div_nonneg ha.le hb.le)
  have hV : v * t ^ 2 ≤ a := by
    have h := pow_le_pow_left₀ (mul_nonneg ht.le hS)
      (mul_le_mul_of_nonneg_left hS₀ ht.le) 2
    rw [htMul, mul_pow, Real.sq_sqrt (mul_nonneg hv ha.le)] at h
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [h]
  have hBound : -(t * (2 * d)) + v * t ^ 2 / 2 ≤ -a := by
    have h : t * (2 * d) = 2 * a := by rw [← mul_left_comm, htMul]
    rw [h]
    calc
      _ ≤ -(2 * a) + a / 2 := add_le_add_left (div_le_div_of_nonneg_right hV (by norm_num)) _
      _ ≤ _ := by linarith only [ha.le]
  have hAbs : |t| ≤ b := (abs_of_pos ht).symm ▸ htb
  have hNeg : |-t| ≤ b := by simpa only [abs_neg] using hAbs
  have hP : μ.real {sample | 2 * d ≤ X sample} ≤ Real.exp (-a) := by
    calc
      _ ≤ Real.exp (-t * (2 * d)) * mgf X μ t := measure_ge_le_exp_mul_mgf _ ht.le (hInt t hAbs)
      _ ≤ Real.exp (-t * (2 * d)) * Real.exp (v * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hMgf t hAbs) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, neg_mul]; exact Real.exp_le_exp.mpr hBound
  have hN : μ.real {sample | X sample ≤ -(2 * d)} ≤ Real.exp (-a) := by
    calc
      _ ≤ Real.exp (-(-t) * -(2 * d)) * mgf X μ (-t) :=
        measure_le_le_exp_mul_mgf _ (neg_nonpos.mpr ht.le) (hInt (-t) hNeg)
      _ ≤ Real.exp (-(-t) * -(2 * d)) * Real.exp (v * (-t) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hMgf (-t) hNeg) (Real.exp_pos _).le
      _ ≤ _ := by rw [← Real.exp_add, neg_neg, mul_neg, neg_sq]; exact Real.exp_le_exp.mpr hBound
  rw [show {sample | 2 * d ≤ |X sample|} = {sample | 2 * d ≤ X sample} ∪
      {sample | X sample ≤ -(2 * d)} by
    ext sample
    simp [le_abs, le_neg]]
  exact (measureReal_union_le _ _).trans ((add_le_add hP hN).trans_eq (by ring))

theorem weighted_independent_cells_local_mgf {I : Type*} [Fintype I] (X : I → Ω → ℝ)
    (hMeas : ∀ i, Measurable (X i)) (hInd : iIndepFun X μ) (w v : I → ℝ)
    {b W t : ℝ} (hW : 0 < W) (hCoeff : ∀ i, |w i| ≤ W) (ht : |t| ≤ b / W)
    (hX : ∀ i s, |s| ≤ b → mgf (X i) μ s ≤ Real.exp (v i * s ^ 2 / 2)) :
    mgf (fun sample ↦ ∑ i, w i * X i sample) μ t ≤ Real.exp ((∑ i, w i ^ 2 * v i) * t ^ 2 / 2) := by
  let Z (i : I) (sample : Ω) := w i * X i sample
  have hZ : iIndepFun Z μ := hInd.comp (fun i a ↦ w i * a) (fun _ ↦ measurable_const.mul measurable_id)
  have hct (i : I) : |t * w i| ≤ b := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hCoeff i) (abs_nonneg _)).trans ((le_div_iff₀ hW).mp ht)
  have hT (i : I) : mgf (Z i) μ t = mgf (X i) μ (t * w i) := by simp [mgf, Z, mul_assoc]
  have hSum : (fun sample ↦ ∑ i, w i * X i sample) = ∑ i, Z i := by
    funext sample
    simp [Z, Finset.sum_apply]
  rw [hSum, hZ.mgf_sum (fun i ↦ (hMeas i).const_mul _) Finset.univ]
  simp_rw [hT]
  calc
    _ ≤ ∏ i, Real.exp (v i * (t * w i) ^ 2 / 2) :=
      Finset.prod_le_prod (fun _ _ ↦ mgf_nonneg) (fun i _ ↦ hX i (t * w i) (hct i))
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring

end FixedMass
