import PAM4D.ParametrixFourierWeights
import PAM4D.ParametrixResidualExpectation
import PAM4D.TorusFourierBasis
import PAM4D.TorusFreeResolvent

/-!
# Second-moment bounds on the retained torus operators

The lattice estimate and Parseval turn the modewise variance of a centered
coefficient into its expected squared operator norm.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L ε : ℝ} [Fact (0 < L)]

theorem continuous_torusOperatorKernelCoeff (k l : Grid 4) :
    Continuous (fun J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L ↦ torusOperatorKernelCoeff J k l) := by
  unfold torusOperatorKernelCoeff
  exact continuous_const.inner (ContinuousLinearMap.apply ℂ (PhysicalTorusL2 L) (torusOperatorMode L l)).continuous

/-- The bound extends to infinite Fourier energy and hence can be used
pointwise in a nonnegative integral. -/
theorem torusOperator_ofReal_norm_sq_le_fourier_energy (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) :
    ENNReal.ofReal (‖J‖ ^ 2) ≤ ∑' kl : Grid 4 × Grid 4,
      ENNReal.ofReal (‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2) := by
  let e := ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (‖torusOperatorKernelCoeff J kl.1 kl.2‖ ^ 2)
  change _ ≤ e
  by_cases he : e = ⊤
  · rw [he]; exact le_top
  · rw [← ENNReal.ofReal_toReal he]
    exact ENNReal.ofReal_le_ofReal (torusOperator_norm_sq_le_fourier_energy J ENNReal.toReal_nonneg
      ((ENNReal.ofReal_toReal he).symm.le))

/-- Uniform-in-period operator bound from the centered Fourier variances,
in the unit-normalized torus Fourier basis. -/
theorem parametrixOperatorL2_of_fourier_variance :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ε : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (J : Ω → PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) {A : ℝ}, 0 ≤ A →
        AEStronglyMeasurable J P →
        (∀ k l, (∫⁻ ω, ENNReal.ofReal (‖torusOperatorKernelCoeff (J ω) k l‖ ^ 2) ∂P) ≤
          ENNReal.ofReal (A ^ 2 * L⁻¹ ^ 4) * parametrixMatrixWeight L ε k l) →
        MemLp J 2 P ∧ residualCoefficientL2 P J ≤ C * L ^ 2 * ε⁻¹ ^ 2 * A := by
  obtain ⟨C, hC, hCbound⟩ := parametrixMatrixWeight_sum
  refine ⟨Real.sqrt C.toReal, Real.sqrt_nonneg _, ?_⟩
  intro L ε hLpos hL hε hε₁ J A hA hJ hM
  let W (kl : Grid 4 × Grid 4) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (‖torusOperatorKernelCoeff (J ω) kl.1 kl.2‖ ^ 2)
  have hW (kl : Grid 4 × Grid 4) : AEMeasurable (W kl) P :=
    (((continuous_torusOperatorKernelCoeff kl.1 kl.2).comp_aestronglyMeasurable hJ).norm.pow 2).aemeasurable.ennreal_ofReal
  have hL₀ : 0 < L := hLpos.out
  have hbound : (∫⁻ ω, ENNReal.ofReal (‖J ω‖ ^ 2) ∂P) ≤
      ENNReal.ofReal (C.toReal * L ^ 4 * ε⁻¹ ^ 4 * A ^ 2) := by
    calc
      _ ≤ ∫⁻ ω, ∑' kl : Grid 4 × Grid 4, W kl ω ∂P :=
        lintegral_mono fun ω ↦ torusOperator_ofReal_norm_sq_le_fourier_energy (J ω)
      _ = ∑' kl : Grid 4 × Grid 4, ∫⁻ ω, W kl ω ∂P := lintegral_tsum hW
      _ ≤ ∑' kl : Grid 4 × Grid 4, ENNReal.ofReal (A ^ 2 * L⁻¹ ^ 4) *
          parametrixMatrixWeight L ε kl.1 kl.2 := ENNReal.tsum_le_tsum fun kl ↦ hM kl.1 kl.2
      _ ≤ ENNReal.ofReal (A ^ 2 * L⁻¹ ^ 4) * (C * ENNReal.ofReal (L ^ 8 * ε⁻¹ ^ 4)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_left' (hCbound hL hε hε₁) _
      _ = _ := by
        rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hL₀.ne']
        ring
  have hNonneg : 0 ≤ᵐ[P] fun ω ↦ ‖J ω‖ ^ 2 := .of_forall fun _ ↦ sq_nonneg _
  have hInt : Integrable (fun ω ↦ ‖J ω‖ ^ 2) P :=
    ⟨hJ.norm.pow 2, (hasFiniteIntegral_iff_ofReal hNonneg).2 (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hJ).2 hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg] at hbound
  calc
    _ ≤ Real.sqrt (C.toReal * L ^ 4 * ε⁻¹ ^ 4 * A ^ 2) :=
      Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound)
    _ = _ := by
      have h := Real.sq_sqrt (ENNReal.toReal_nonneg (a := C))
      rw [← h]
      have hsq : (Real.sqrt C.toReal) ^ 2 * L ^ 4 * ε⁻¹ ^ 4 * A ^ 2 =
          (Real.sqrt C.toReal * L ^ 2 * ε⁻¹ ^ 2 * A) ^ 2 := by
        ring
      rw [hsq, Real.sqrt_sq (by positivity)]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]

/-- Recombine the centered Hilbert-space bound with a deterministic
translation-invariant mean using its diagonal, rather than its total energy. -/
theorem parametrixOperatorL2_of_variance_and_mean [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ε : ℝ} [Fact (0 < L)], 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∀ (J : Ω → PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L)
        (M : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) {A B : ℝ},
        0 ≤ A → 0 ≤ B → AEStronglyMeasurable J P →
        (∀ k, ‖torusOperatorKernelCoeff M k k‖ ≤ B) →
        (∀ k l, k ≠ l → torusOperatorKernelCoeff M k l = 0) →
        (∀ k l, (∫⁻ ω, ENNReal.ofReal (‖torusOperatorKernelCoeff (J ω - M) k l‖ ^ 2) ∂P) ≤
          ENNReal.ofReal (A ^ 2 * L⁻¹ ^ 4) * parametrixMatrixWeight L ε k l) →
        MemLp J 2 P ∧ residualCoefficientL2 P J ≤ C * L ^ 2 * ε⁻¹ ^ 2 * A + B := by
  obtain ⟨C, hC, hEstimate⟩ := parametrixOperatorL2_of_fourier_variance (P := P)
  refine ⟨C, hC, ?_⟩
  intro L ε _ hL hε hε₁ J M A B hA hB hJ hDiag hOff hCov
  let F : Ω → PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L := fun ω ↦ J ω - M
  let K : Ω → PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L := fun _ ↦ M
  have hF : AEStronglyMeasurable F P := hJ.sub aestronglyMeasurable_const
  obtain ⟨hFLp, hFL2⟩ := hEstimate hL hε hε₁ F hA hF hCov
  have hKLp : MemLp K 2 P := memLp_const M
  have he : F + K = J := funext fun ω ↦ sub_add_cancel (J ω) M
  refine ⟨he ▸ hFLp.add hKLp, ?_⟩
  rw [← he]
  refine (residualCoefficientL2_add_le hFLp hKLp).trans (add_le_add hFL2 ?_)
  rw [residualCoefficientL2_const]
  exact torusOperator_norm_le_of_diagonal M hB hDiag hOff

end PAM4D
