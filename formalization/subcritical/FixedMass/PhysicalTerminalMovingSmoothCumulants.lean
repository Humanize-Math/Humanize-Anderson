import FixedMass.PhysicalTerminalMovingModeCumulants
import FixedMass.PhysicalFiniteComplexModes

/-! The uniform higher cumulants pass to the actual low-projected
smooth Green pairings. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingSmoothCumulants_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem sum_abs_physicalFiniteComplexWeight_le
    (s : Finset (Grid 4 × Grid 4)) (b : Grid 4 × Grid 4 → ℂ) :
    (∑ j : Option (↥s × Bool), |physicalFiniteComplexWeight b j|) ≤ 2*(∑ j ∈ s, ‖b j‖) := by
  classical
  rw [Fintype.sum_option]
  simp only [physicalFiniteComplexWeight,abs_zero,zero_add]
  rw [Fintype.sum_prod_type,Finset.mul_sum,← Finset.sum_attach s (fun j ↦ (2 : ℝ)*‖b j‖)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,abs_neg]
  calc
    _ ≤ ‖b j.1‖+‖b j.1‖ := add_le_add (Complex.abs_im_le_norm _) (Complex.abs_re_le_norm _)
    _ = (2 : ℝ)*‖b j.1‖ := by ring

theorem summable_native_green_modePair_abs {m : ℝ} (hm : 0 < m) (F : C(UnitTorus, ℂ))
    (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    let a (j : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 F)) j
    Summable (fun j : Grid 4 × Grid 4 ↦ ‖conj (a j.1)*a j.2‖) := by
  intro a
  let b (j : Grid 4 × Grid 4) := conj (a j.1)*a j.2
  have hS₀ := summable_native_green_source_modePair_envelope hm F hF 0
  refine Summable.of_nonneg_of_le (fun j ↦ norm_nonneg (b j)) (fun j ↦ ?_) (hS₀.mul_left 2)
  have h : 0 ≤ Real.exp 2*(‖(0 : ℂ)‖+1+(torusCovarianceEndpointLipschitzConstant
      ![j.1,-j.1] ![j.2,-j.2] : ℝ)) := by positivity
  change ‖b j‖ ≤ 2*(‖b j‖*((1+Real.exp 2*(‖(0 : ℂ)‖+1+(torusCovarianceEndpointLipschitzConstant
      ![j.1,-j.1] ![j.2,-j.2] : ℝ)))/2))
  nlinarith only [mul_nonneg (norm_nonneg (b j)) h]

set_option maxHeartbeats 2600000 in
theorem tendsto_physical_terminal_native_lowPairing_higherCumulant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀) (k : ℕ) (hk : 3 ≤ k)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε*φ.radius ≤ A*terminalPhysicalRadius ε)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw P L (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2))))
    (F : C(UnitTorus, ℂ)) (hF : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F (torusProjection4 1 x))) :
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      let u := bareGreen m hm (terminalLowProjection (r^2) (torusInitialDataL2 F))
      realTestedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (fun p ↦ ((coupling strength ε : ℂ)⁻¹ * ⟪u,V 0 p u⟫_ℂ).re) k) cutoffFilter (𝓝 0) := by
  classical
  let a (j : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 F)) j
  let b (j : Grid 4 × Grid 4) := conj (a j.1)*a j.2
  have hS : Summable (fun j ↦ ‖b j‖) := summable_native_green_modePair_abs hm F hF
  let S (ε : ℝ) := (terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2)).product
    (terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2))
  let J (ε : ℝ) := Option (↥(S ε) × Bool)
  let tests (ε : ℝ) := physicalFiniteComplexComponent 0 (s := S ε)
  let w (ε : ℝ) := physicalFiniteComplexWeight (s := S ε) b
  let M := 2*∑' j, ‖b j‖
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hw (ε : ℝ) : ∑ j : J ε, |w ε j| ≤ M := (sum_abs_physicalFiniteComplexWeight_le (S ε) b).trans
    (mul_le_mul_of_nonneg_left (hS.sum_le_tsum (S ε) (fun _ _ ↦ norm_nonneg _)) (by norm_num))
  have hLow (ε : ℝ) (j : J ε) : (tests ε j).leftMode ∈ terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2) ∧
      (tests ε j).rightMode ∈ terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2) := by
    cases j with
    | none =>
        have h0 := (mem_terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2) 0).2 (by simp [squareSum,periodicFrequency,gridPoint])
        exact ⟨h0,h0⟩
    | some j =>
        exact Finset.mem_product.mp j.1.property
  have h := tendsto_physical_terminal_movingLowModeObservation_higherCumulant hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ k hk φ W n q counterterm hReach hGap hTail J tests w hM
    (Eventually.of_forall hw) (Eventually.of_forall hLow)
  apply h.congr
  intro ε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
  let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  let u := bareGreen m hm (terminalLowProjection (r^2) (torusInitialDataL2 F))
  change realTestedCumulant μ (physicalFiniteModeObservation V (coupling strength ε) (tests ε) (w ε)) k =
    realTestedCumulant μ (fun p ↦ ((coupling strength ε : ℂ)⁻¹ * ⟪u,V 0 p u⟫_ℂ).re) k
  apply congrArg (fun G ↦ realTestedCumulant μ G k)
  funext p
  change physicalFiniteModeObservation V (coupling strength ε) (physicalFiniteComplexComponent 0 (s := S ε))
    (physicalFiniteComplexWeight b) p = _
  rw [physicalFiniteModeObservation_complexWeight]
  congr 1
  unfold u
  rw [terminal_low_source_kernel_pair_eq_sum hm (pow_pos hr 2),Finset.mul_sum]
  unfold S
  calc
    _ = ∑ i ∈ terminalLowModes (pow_pos hr 2), ∑ j ∈ terminalLowModes (pow_pos hr 2),
        b (i,j)*((coupling strength ε : ℂ)⁻¹*torusOperatorKernelCoeff (V 0 p) i j) :=
      Finset.sum_product _ _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [b,a,Prod.fst,Prod.snd]
        ring

end
end FixedMass
