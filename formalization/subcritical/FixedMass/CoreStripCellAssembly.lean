import FixedMass.CoreStripVarianceAlmostSure
import FixedMass.CoreStripVarianceComparison

/-! Closing the finite core/strip calculation when full box integrals
are replaced by their regional versions. All norm errors are
almost-sure errors under the actual sample law. -/

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def centeredKernelStatistic (μ : Measure Ω) (F : Ω → ℝ) (ω : Ω) : ℝ :=
  F ω - ∫ p, F p ∂μ

private theorem integral_centeredKernelStatistic_eq_zero {F : Ω → ℝ} (hF : Integrable F μ) :
    (∫ p, centeredKernelStatistic μ F p ∂μ) = 0 := by
  simp only [centeredKernelStatistic]
  rw [integral_sub hF (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]

private theorem abs_centeredKernelStatistic_le_of_ae_bound {F : Ω → ℝ} {a : ℝ}
    (hB : ∀ᵐ p ∂μ, |F p| ≤ a) : ∀ᵐ p ∂μ, |centeredKernelStatistic μ F p| ≤ 2*a := by
  have hM : |∫ p, F p ∂μ| ≤ a := by
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := F)
        (hB.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  filter_upwards [hB] with p hp
  exact (abs_sub _ _).trans ((add_le_add hp hM).trans_eq (by ring))

set_option maxHeartbeats 850000

theorem log_mgf_centered_box_localization_le
    {I C : Type*} [Fintype I] [Fintype C] [Nonempty C] {J : C → Type*} [∀ c, Fintype (J c)]
    (X X' : I → Ω → ℝ) (Y Y' : ∀ c, J c → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hY : ∀ c j, Measurable (Y c j)) (hY' : ∀ c j, Measurable (Y' c j))
    (hIndX : iIndepFun X' μ) (hIndY : ∀ c, iIndepFun (Y' c) μ)
    (MX EX : I → ℝ) (MY EY : ∀ c, J c → ℝ)
    (hMX : ∀ i, 0 ≤ MX i) (hEX : ∀ i, 0 ≤ EX i)
    (hMY : ∀ c j, 0 ≤ MY c j) (hEY : ∀ c j, 0 ≤ EY c j)
    (hBX : ∀ i, ∀ᵐ p ∂μ, |X' i p| ≤ MX i)
    (hBY : ∀ c j, ∀ᵐ p ∂μ, |Y' c j p| ≤ MY c j)
    (hDX : ∀ i, ∀ᵐ p ∂μ, |X i p-X' i p| ≤ EX i)
    (hDY : ∀ c j, ∀ᵐ p ∂μ, |Y c j p-Y' c j p| ≤ EY c j)
    (u : ℝ) {h δ : ℝ} (hh : 2 < h)
    (hTiltX : ∀ i, |(1-2/h)⁻¹*u| * (2*MX i) ≤ δ)
    (hTiltY : ∀ c j, |((Fintype.card C : ℝ)*(h*u))| * (2*MY c j) ≤ δ)
    (hTiltE : |h*u| * (2*((∑ i, EX i)+(∑ c, ∑ j, EY c j))) ≤ δ) :
    let C₀ := centeredKernelStatistic μ
    let Z (p : Ω) := (∑ i, C₀ (X i) p) + (∑ c, ∑ j, C₀ (Y c j) p)
    let T (p : Ω) := ∑ i, C₀ (X' i) p
    let B (p : Ω) := ∑ c, ∑ j, C₀ (Y' c j) p
    let d := 2*((∑ i, EX i)+(∑ c, ∑ j, EY c j))
    Real.log (mgf Z μ u) ≤ u^2/2*Real.exp δ *
      ((1-2/h)⁻¹ * variance T μ + ((Fintype.card C : ℝ)*h) *
        (∑ c, ∑ j, ∫ p, (C₀ (Y' c j) p)^2 ∂μ) + h*d^2) := by
  intro C₀ Z T B d
  let ΔX (i : I) := fun p ↦ X i p - X' i p
  let ΔY (c : C) (j : J c) := fun p ↦ Y c j p - Y' c j p
  let Δ (p : Ω) := (∑ i, ΔX i p) + (∑ c, ∑ j, ΔY c j p)
  let E := C₀ Δ
  let Xc (i : I) := C₀ (X' i)
  let Yc (c : C) (j : J c) := C₀ (Y' c j)
  have hMeasXc (i : I) : Measurable (Xc i) := (hX' i).sub_const _
  have hMeasYc (c : C) (j : J c) : Measurable (Yc c j) := (hY' c j).sub_const _
  have hMeasD : Measurable Δ := (Finset.measurable_sum _ fun i _ ↦ (hX i).sub (hX' i)).add
    (Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun j _ ↦ (hY c j).sub (hY' c j))
  have hMeasE : Measurable E := hMeasD.sub_const _
  have hBoundD : ∀ᵐ p ∂μ, |Δ p| ≤ (∑ i, EX i)+(∑ c, ∑ j, EY c j) := by
    filter_upwards [ae_all_iff.2 hDX,ae_all_iff.2 fun c ↦ ae_all_iff.2 (hDY c)] with p hx hy
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hx i)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hy c j)
  have hIntD : Integrable Δ μ := (integrable_const _).mono' hMeasD.aestronglyMeasurable
    (hBoundD.mono fun _ hp ↦ by simpa only [Real.norm_eq_abs] using hp)
  have hIntX' (i : I) : Integrable (X' i) μ := (integrable_const _).mono' (hX' i).aestronglyMeasurable
    ((hBX i).mono fun _ hp ↦ by simpa only [Real.norm_eq_abs] using hp)
  have hIntY' (c : C) (j : J c) : Integrable (Y' c j) μ :=
    (integrable_const _).mono' (hY' c j).aestronglyMeasurable
      ((hBY c j).mono fun _ hp ↦ by simpa only [Real.norm_eq_abs] using hp)
  have hIdx (i : I) : Integrable (ΔX i) μ :=
    (integrable_const _).mono' ((hX i).sub (hX' i)).aestronglyMeasurable
      ((hDX i).mono fun _ hp ↦ by simpa only [Real.norm_eq_abs,ΔX] using hp)
  have hIdy (c : C) (j : J c) : Integrable (ΔY c j) μ :=
    (integrable_const _).mono' ((hY c j).sub (hY' c j)).aestronglyMeasurable
      ((hDY c j).mono fun _ hp ↦ by simpa only [Real.norm_eq_abs,ΔY] using hp)
  have hIntX (i : I) : Integrable (X i) μ := by
    rw [show X i = ΔX i + X' i from funext (fun p ↦ (sub_add_cancel (X i p) (X' i p)).symm)]
    exact (hIdx i).add (hIntX' i)
  have hIntY (c : C) (j : J c) : Integrable (Y c j) μ := by
    rw [show Y c j = ΔY c j + Y' c j from funext (fun p ↦ (sub_add_cancel (Y c j p) (Y' c j p)).symm)]
    exact (hIdy c j).add (hIntY' c j)
  have hIndXc : iIndepFun Xc μ := hIndX.comp (fun i a ↦ a - ∫ p, X' i p ∂μ)
    (fun _ ↦ measurable_id.sub_const _)
  have hIndYc (c : C) : iIndepFun (Yc c) μ := (hIndY c).comp (fun j a ↦ a - ∫ p, Y' c j p ∂μ)
    (fun _ ↦ measurable_id.sub_const _)
  have hIntSum : (∫ p, Δ p ∂μ) =
      (∑ i, ((∫ p, X i p ∂μ) - ∫ p, X' i p ∂μ)) +
      (∑ c, ∑ j, ((∫ p, Y c j p ∂μ) - ∫ p, Y' c j p ∂μ)) := by
    unfold Δ
    rw [integral_add (integrable_finset_sum _ (fun i _ ↦ hIdx i))
      (integrable_finset_sum _ (fun c _ ↦ integrable_finset_sum _ (fun j _ ↦ hIdy c j))),
      integral_finset_sum _ (fun i _ ↦ hIdx i),
      integral_finset_sum _ (fun c _ ↦ integrable_finset_sum _ (fun j _ ↦ hIdy c j))]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ integral_sub (hIntX i) (hIntX' i)
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_finset_sum _ (fun j _ ↦ hIdy c j)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_sub (hIntY c j) (hIntY' c j)
  have hEq : Z = fun p ↦ T p + B p + E p := by
    funext p
    dsimp only [Z,T,B,E,C₀,centeredKernelStatistic]
    rw [hIntSum]
    simp only [Δ,ΔX,ΔY,Finset.sum_sub_distrib]
    abel
  rw [hEq]
  exact log_mgf_core_strip_decomposition_le_ae Xc Yc E hMeasXc hMeasYc hMeasE hIndXc hIndYc
    (fun i ↦ 2*MX i) (fun c j ↦ 2*MY c j) d
    (fun i ↦ mul_nonneg zero_le_two (hMX i)) (fun c j ↦ mul_nonneg zero_le_two (hMY c j))
    (mul_nonneg zero_le_two (add_nonneg (Finset.sum_nonneg fun i _ ↦ hEX i)
      (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun j _ ↦ hEY c j)))
    (fun i ↦ abs_centeredKernelStatistic_le_of_ae_bound (hBX i))
    (fun c j ↦ abs_centeredKernelStatistic_le_of_ae_bound (hBY c j))
    (abs_centeredKernelStatistic_le_of_ae_bound hBoundD)
    (fun i ↦ integral_centeredKernelStatistic_eq_zero (hIntX' i))
    (fun c j ↦ integral_centeredKernelStatistic_eq_zero (hIntY' c j))
    (integral_centeredKernelStatistic_eq_zero hIntD) u hh hTiltX hTiltY hTiltE

end FixedMass
