import PAM4D.PhysicalMollifierMass

/-! Physical L¹ bounds for the dilated and periodized real mollifier. -/

open Function MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

theorem torusRealMollifier_abs_le_periodized_abs {L R : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ}
    (hSupp : ∀ x, R < ‖x‖ → φ x = 0) (x : PAMTorus L) :
    |torusRealMollifier L φ x| ≤ torusRealMollifier L (fun y ↦ |φ y|) x := by
  let z := torusRepresentative4 L x
  have hz : z ∈ periodCell L := by
    rw [periodCell_eq_pi (show 0 < L from Fact.out)]
    intro j hj
    simpa only [z,torusRepresentative4,zero_add] using
      (AddCircle.measurableEquivIco L 0 (x j)).2
  have h₁ (y : Coordinates 4) (hy : R < ‖y‖) : (φ y : ℂ) = 0 := by simp [hSupp y hy]
  have h₂ (y : Coordinates 4) (hy : R < ‖y‖) : ((|φ y| : ℝ) : ℂ) = 0 := by simp [hSupp y hy]
  let S := mollifierStencil 4 R
  have hRe (f : Coordinates 4 → ℝ) :
      (∑ k ∈ S, (f (z + gridPoint L k) : ℂ)).re = ∑ k ∈ S, f (z + gridPoint L k) := by
    simpa only [Complex.reCLM_apply,Complex.ofReal_re] using
      (map_sum Complex.reCLM (fun k ↦ (f (z + gridPoint L k) : ℂ)) S)
  change |(mollifierPeriodize L (fun y ↦ (φ y : ℂ)) z).re| ≤
    (mollifierPeriodize L (fun y ↦ ((|φ y| : ℝ) : ℂ)) z).re
  rw [mollifierPeriodize_eq_stencil hL hR _ h₁ hz, mollifierPeriodize_eq_stencil hL hR _ h₂ hz]
  rw [show (mollifierStencil 4 R) = S from rfl, hRe φ,hRe (fun y ↦ |φ y|)]
  exact Finset.abs_sum_le_sum_abs _ _

theorem torusRealMollifier_integral_abs_le {L R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hI : Integrable φ) (hBound : ∀ x, |φ x| ≤ B)
    (hSupp : ∀ x, R < ‖x‖ → φ x = 0) :
    (∫ x, |torusRealMollifier L φ x|) ≤ ∫ x, |φ x| := by
  let f (z : Coordinates 4) := |φ z|
  have hf : Measurable f := continuous_abs.measurable.comp hφ
  have hfs (z : Coordinates 4) (hz : R < ‖z‖) : f z = 0 := by simp [f,hSupp z hz]
  have hfb (z : Coordinates 4) : |f z| ≤ B := by simpa only [f,abs_abs] using hBound z
  have hfm : Measurable (torusRealMollifier L f) := torusRealMollifier_measurable hL hR hf hfs
  have hfm' : Measurable (fun x ↦ |torusRealMollifier L φ x|) :=
    continuous_abs.measurable.comp (torusRealMollifier_measurable hL hR hφ hSupp)
  have hInt : Integrable (torusRealMollifier L f) := by
    refine (integrable_const ((mollifierStencil 4 R).card * B)).mono' hfm.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs] using torusRealMollifier_abs_le hL hR hfs hfb x
  have hInt' : Integrable (fun x ↦ |torusRealMollifier L φ x|) := by
    refine (integrable_const ((mollifierStencil 4 R).card * B)).mono' hfm'.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs,abs_abs] using torusRealMollifier_abs_le hL hR hSupp hBound x
  exact (integral_mono hInt' hInt (torusRealMollifier_abs_le_periodized_abs hL hR hSupp)).trans_eq
    (torusRealMollifier_integral hL hR f hf hI.abs hfs)

theorem realMollifierDilation4_integral_abs {ε : ℝ} (hε : 0 < ε) (φ : Coordinates 4 → ℝ) :
    (∫ x, |realMollifierDilation4 ε φ x|) = ∫ x, |φ x| := by
  have h (x : Coordinates 4) :
      |realMollifierDilation4 ε φ x| = realMollifierDilation4 ε (fun z ↦ |φ z|) x := by
    simp only [realMollifierDilation4,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (ε^4)⁻¹)]
  simp_rw [h]
  exact realMollifierDilation4_integral hε _

/-- Physical dilation and Haar periodization never increase the L¹
mass of a compactly supported signed mollifier. -/
theorem torusRealMollifier_dilation_integral_abs_le {L ε R B : ℝ} [Fact (0 < L)]
    (hL : 1 ≤ L) (hε : 0 < ε) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ}
    (hφ : Measurable φ) (hI : Integrable φ) (hBound : ∀ x, |φ x| ≤ B)
    (hSupp : ∀ x, R < ‖x‖ → φ x = 0) :
    (∫ x, |torusRealMollifier L (realMollifierDilation4 ε φ) x|) ≤ ∫ x, |φ x| := by
  have hDil : Integrable (realMollifierDilation4 ε φ) :=
    (hI.comp_smul (inv_ne_zero hε.ne')).const_mul _
  exact (torusRealMollifier_integral_abs_le hL (mul_nonneg hε.le hR)
    (realMollifierDilation4_measurable ε hφ) hDil
    (realMollifierDilation4_abs_bound hε hBound) (realMollifierDilation4_support hε hSupp)).trans_eq
    (realMollifierDilation4_integral_abs hε φ)

end PAM4D
