import PAM4D.WilsonDuhamelMass
import PAM4D.TaggedMean

/-!
# Backward integration at the actual terminal clock
-/

open Filter Function MeasureTheory Set
open scoped BigOperators Interval Topology

noncomputable section
namespace PAM4D

set_option maxHeartbeats 650000 in
theorem wilsonMean_backward_of_integral {T : ℝ} (hT : 0 < T) {b f : ℝ → ℂ}
    (hI : IntegrableOn f (Ioo 0 T))
    (hD : ∀ t ∈ Ioo 0 T, b t = b 0 + ∫ v in Ioo 0 t, f v)
    (hTerm : Tendsto b (𝓝[<] T) (𝓝 0)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    b t = -(∫ v in t..T, f v) := by
  have hInt : IntervalIntegrable f volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    change Integrable f ((volume : Measure ℝ).restrict (Ioc 0 T))
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  let g (v : ℝ) := b 0 + ∫ s in (0 : ℝ)..v, f s
  have hg : ContinuousOn g (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hInt (left_mem_uIcc : (0 : ℝ) ∈ [[0,T]])
    rw [uIcc_of_le hT.le] at h
    exact continuousOn_const.add h
  have hEq {v : ℝ} (hv : v ∈ Ioo 0 T) : b v = g v := by
    change b v = b 0 + ∫ s in (0 : ℝ)..v, f s
    rw [hD v hv, intervalIntegral.integral_of_le hv.1.le, ← restrict_Ioo_eq_restrict_Ioc]
  have hEvent : ∀ᶠ v in 𝓝[<] T, v ∈ Ioo 0 T := by
    have hPos : ∀ᶠ v in 𝓝[<] T, 0 < v := nhdsWithin_le_nhds (Ioi_mem_nhds hT)
    exact hPos.and (self_mem_nhdsWithin : ∀ᶠ v in 𝓝[<] T, v < T)
  have hgT : Tendsto g (𝓝[<] T) (𝓝 (g T)) := by
    have h := (hg T ⟨hT.le,le_rfl⟩).tendsto
    exact h.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hEvent.mono fun _ hv ↦ ⟨hv.1.le,hv.2.le⟩)))
  have hZero : g T = 0 := tendsto_nhds_unique hgT (hTerm.congr' (hEvent.mono fun _ hv ↦ hEq hv))
  have hb : b t = b 0 + ∫ v in (0 : ℝ)..t, f v := by
    by_cases hz : t = 0
    · subst t
      simp
    · exact hEq ⟨lt_of_le_of_ne ht.1 (Ne.symm hz), ht.2⟩
  have hI₀ : IntervalIntegrable f volume 0 t := hInt.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right ht.2.le)
  have hI₁ : IntervalIntegrable f volume t T := hInt.mono_set (by
    rw [uIcc_of_le ht.2.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc_left ht.1)
  have hx := intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁
  change b 0 + (∫ v in (0 : ℝ)..T, f v) = 0 at hZero
  rw [← hx, ← add_assoc, ← hb] at hZero
  exact eq_neg_of_add_eq_zero_left hZero

theorem wilsonMean_backward_scaled {ε T : ℝ} (hT : 0 < T) {b f : ℝ → ℂ}
    (hI : IntegrableOn f (Ioo 0 T))
    (hD : ∀ t ∈ Ioo 0 T, b t = b 0 + ∫ v in Ioo 0 t, f v)
    (hTerm : Tendsto b (𝓝[<] T) (𝓝 0)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    wilsonLogRadius ε t ^ 2 • b t = -∫ v in t..T,
      Real.exp (-2 * (v - t)) • (wilsonLogRadius ε v ^ 2 • f v) := by
  have hScale (v : ℝ) : Real.exp (-2 * (v - t)) * wilsonLogRadius ε v ^ 2 = wilsonLogRadius ε t ^ 2 := by
    unfold wilsonLogRadius
    rw [mul_pow, mul_pow, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  simp_rw [smul_smul, hScale]
  rw [wilsonMean_backward_of_integral hT hI hD hTerm ht, smul_neg, intervalIntegral.integral_smul]

set_option maxHeartbeats 650000 in
theorem wilsonMean_backward_norm_le {ε T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {b f : ℝ → ℂ}
    (hI : IntegrableOn f (Ioo 0 T))
    (hD : ∀ t ∈ Ioo 0 T, b t = b 0 + ∫ v in Ioo 0 t, f v)
    (hTerm : Tendsto b (𝓝[<] T) (𝓝 0))
    (hBound : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 T)), ‖wilsonLogRadius ε v ^ 2 • f v‖ ≤ C)
    {t : ℝ} (ht : t ∈ Ico 0 T) : ‖wilsonLogRadius ε t ^ 2 • b t‖ ≤ C / 2 := by
  let r := wilsonLogRadius ε
  let K (v : ℝ) := Real.exp (-2 * (v-t))
  have hK : Continuous K := by dsimp [K]; fun_prop
  let F (v : ℝ) := K v • (r v ^ 2 • f v)
  let J (v : ℝ) := C * K v
  have hI₀ : IntervalIntegrable f volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    change Integrable f ((volume : Measure ℝ).restrict (Ioc 0 T))
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  have hI₁ : IntervalIntegrable f volume t T := hI₀.mono_set (by
    rw [uIcc_of_le ht.2.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc_left ht.1)
  have hKScale (v : ℝ) : K v * r v ^ 2 = r t ^ 2 := by
    dsimp [K,r,wilsonLogRadius]
    rw [mul_pow, mul_pow, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  have hNorm (v : ℝ) : ‖F v‖ = r t ^ 2 * ‖f v‖ := by
    change ‖K v • (r v ^ 2 • f v)‖ = _
    rw [smul_smul, hKScale, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  have hFi : IntervalIntegrable (fun v ↦ ‖F v‖) volume t T := by
    simp_rw [hNorm]
    exact hI₁.norm.const_mul _
  have hJi : IntervalIntegrable J volume t T := (continuous_const.mul hK).intervalIntegrable _ _
  have hAE : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Icc t T)), ‖F v‖ ≤ J v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hB := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1) (le_rfl : (volume : Measure ℝ) ≤ volume)) hBound
    filter_upwards [hB] with v hv
    change ‖K v • (r v ^ 2 • f v)‖ ≤ C * K v
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm C]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
  rw [wilsonMean_backward_scaled hT hI hD hTerm ht, norm_neg]
  refine (intervalIntegral.norm_integral_le_integral_norm (f := F) ht.2.le).trans ?_
  refine (intervalIntegral.integral_mono_ae_restrict ht.2.le hFi hJi hAE).trans ?_
  change (∫ v in t..T, C * K v) ≤ C / 2
  rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using (backward_mean_kernel_mass (t := t) (T := T))) hC

set_option maxHeartbeats 650000 in
theorem wilsonMean_backward_norm_sum_le {ι : Type*} (S : Finset ι) {ε T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (b f : ι → ℝ → ℂ) (hI : ∀ i ∈ S, IntegrableOn (f i) (Ioo 0 T))
    (hD : ∀ i ∈ S, ∀ t ∈ Ioo 0 T, b i t = b i 0 + ∫ v in Ioo 0 t, f i v)
    (hTerm : ∀ i ∈ S, Tendsto (b i) (𝓝[<] T) (𝓝 0))
    (hBound : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      (∑ i ∈ S, ‖wilsonLogRadius ε v ^ 2 • f i v‖) ≤ C)
    {t : ℝ} (ht : t ∈ Ico 0 T) : (∑ i ∈ S, ‖wilsonLogRadius ε t ^ 2 • b i t‖) ≤ C / 2 := by
  let r := wilsonLogRadius ε
  let K (v : ℝ) := Real.exp (-2 * (v-t))
  have hK : Continuous K := by dsimp [K]; fun_prop
  let F (i : ι) (v : ℝ) := K v • (r v ^ 2 • f i v)
  let J (v : ℝ) := C * K v
  have hKScale (v : ℝ) : K v * r v ^ 2 = r t ^ 2 := by
    dsimp [K,r,wilsonLogRadius]
    rw [mul_pow, mul_pow, mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    ring
  have hFi (i : ι) (hi : i ∈ S) : IntervalIntegrable (fun v ↦ ‖F i v‖) volume t T := by
    have hI₀ : IntervalIntegrable (f i) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      change Integrable (f i) ((volume : Measure ℝ).restrict (Ioc 0 T))
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact hI i hi
    have hI₁ : IntervalIntegrable (f i) volume t T := hI₀.mono_set (by
      rw [uIcc_of_le ht.2.le, uIcc_of_le hT.le]
      exact Icc_subset_Icc_left ht.1)
    simp only [F, smul_smul, hKScale, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact hI₁.norm.const_mul _
  have hJi : IntervalIntegrable J volume t T := (continuous_const.mul hK).intervalIntegrable _ _
  have hAE : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Icc t T)), (∑ i ∈ S, ‖F i v‖) ≤ J v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have hB := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ht.1) (le_rfl : (volume : Measure ℝ) ≤ volume)) hBound
    filter_upwards [hB] with v hv
    change (∑ i ∈ S, ‖K v • (r v ^ 2 • f i v)‖) ≤ C * K v
    have hNorm (i : ι) : ‖K v • (r v ^ 2 • f i v)‖ = K v * ‖r v ^ 2 • f i v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ K v from (Real.exp_pos _).le)]
    simp_rw [hNorm, ← Finset.mul_sum]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
  calc
    _ ≤ ∑ i ∈ S, ∫ v in t..T, ‖F i v‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [wilsonMean_backward_scaled hT (hI i hi) (hD i hi) (hTerm i hi) ht, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm (f := F i) ht.2.le
    _ = ∫ v in t..T, ∑ i ∈ S, ‖F i v‖ := (intervalIntegral.integral_finset_sum hFi).symm
    _ ≤ ∫ v in t..T, J v := intervalIntegral.integral_mono_ae_restrict ht.2.le
      ⟨integrable_finset_sum S (fun i hi ↦ (hFi i hi).1), integrable_finset_sum S (fun i hi ↦ (hFi i hi).2)⟩ hJi hAE
    _ ≤ C / 2 := by
      change (∫ v in t..T, C * K v) ≤ C / 2
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using (backward_mean_kernel_mass (t := t) (T := T))) hC

end PAM4D
