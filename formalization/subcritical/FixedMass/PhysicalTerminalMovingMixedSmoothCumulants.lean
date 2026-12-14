import FixedMass.PhysicalTerminalMovingSmoothCumulants
import FixedMass.PhysicalTerminalCanonicalNoiseModes
import FixedMass.PhysicalTerminalOriginalNoiseMoments
import FixedMass.PhysicalTerminalGapTestMoment

/-! Higher cumulants of a finite collection of native low-mode sources
with the same original white noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingMixedSmoothCumulants_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem tendsto_physical_terminal_native_mixedLowPairing_higherCumulant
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
    {J : Type*} [Fintype J] (F : J → C(UnitTorus, ℂ))
    (hF : ∀ j, ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F j (torusProjection4 1 x)))
    {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)) :
    let T := canonicalTerminalNoiseDirectionTest t
    let ℓ := ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ T
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      let u (j : J) := bareGreen m hm (terminalLowProjection (r^2) (torusInitialDataL2 (F j)))
      realTestedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (fun p ↦ (∑ j, ((coupling strength ε : ℂ)⁻¹ * ⟪u j,V 0 p (u j)⟫_ℂ).re) + W.evaluate ℓ p.1) k)
      cutoffFilter (𝓝 0) := by
  classical
  intro T ℓ
  let r := terminalPhysicalRadius
  let hr := terminalPhysicalRadius_pos
  let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
    hBclamp strength ε (counterterm ε) (q ε)
  let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  letI : ∀ ε, IsProbabilityMeasure (μ ε) := fun ε ↦ physicalScreeningProductLaw_isProbabilityMeasure P _ _
  let u (ε : ℝ) (j : J) := bareGreen m hm (terminalLowProjection ((r ε)^2) (torusInitialDataL2 (F j)))
  let Y (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
    ∑ j, ((coupling strength ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ).re
  let S (ε : ℝ) := (terminalLowModes (pow_pos (hr ε) 2)).product (terminalLowModes (pow_pos (hr ε) 2))
  let a (j : J) (i : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (torusInitialDataL2 (F j))) i
  let b₀ (j : J) (i : Grid 4 × Grid 4) := conj (a j i.1)*a j i.2
  let b (i : Grid 4 × Grid 4) := ∑ j, b₀ j i
  let I (ε : ℝ) := Sum (Option (↥(S ε) × Bool)) (Fin n₀)
  letI : ∀ ε, Inhabited (I ε) := fun _ ↦ ⟨Sum.inl none⟩
  let tests (ε : ℝ) : I ε → PhysicalFourierComponent :=
    Sum.elim (physicalFiniteComplexComponent 0 (s := S ε)) (fun j ↦ canonicalTerminalNoiseComponent j.val)
  let w (ε : ℝ) : I ε → ℝ :=
    Sum.elim (physicalFiniteComplexWeight (s := S ε) b) (fun j ↦ t j*canonicalTerminalNoiseWeight j.val)
  let M := 2*(∑' i, ‖b i‖)+(∑ j : Fin n₀, |t j*canonicalTerminalNoiseWeight j.val|)
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ norm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hS (j : J) : Summable (fun i ↦ ‖b₀ j i‖) := summable_native_green_modePair_abs hm (F j) (hF j)
  have hSF (s : Finset J) : Summable (fun i ↦ ∑ j ∈ s, ‖b₀ j i‖) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using (summable_zero : Summable (fun _ : Grid 4 × Grid 4 ↦ (0 : ℝ)))
    | insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using (hS j).add ih
  have hS' : Summable (fun i ↦ ‖b i‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun i ↦ norm_sum_le Finset.univ (fun j ↦ b₀ j i)) (hSF Finset.univ)
  have hw (ε : ℝ) : ∑ j : I ε, |w ε j| ≤ M := by
    rw [Fintype.sum_sum_type]
    exact add_le_add_right ((sum_abs_physicalFiniteComplexWeight_le (S ε) b).trans
      (mul_le_mul_of_nonneg_left (hS'.sum_le_tsum (S ε) (fun _ _ ↦ norm_nonneg _)) (by norm_num))) _
  let fixedModes := (Finset.univ : Finset (Fin n₀)).image (fun j ↦ (canonicalTerminalNoiseMode j.val).1)
  have hLow : ∀ᶠ ε in cutoffFilter, ∀ j : I ε,
      (tests ε j).leftMode ∈ terminalLowModes (pow_pos (hr ε) 2) ∧ (tests ε j).rightMode ∈ terminalLowModes (pow_pos (hr ε) 2) := by
    filter_upwards [eventually_subset_terminalLowModes fixedModes] with ε hFixed j
    have h0 := (mem_terminalLowModes (pow_pos (hr ε) 2) 0).2 (by simp [squareSum,periodicFrequency,gridPoint])
    rcases j with j | j
    · cases j with
      | none => exact ⟨h0,h0⟩
      | some j => exact Finset.mem_product.mp j.1.property
    · exact ⟨h0,hFixed (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hMoving := tendsto_physical_terminal_movingLowModeObservation_higherCumulant hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ k hk φ W n q counterterm hReach hGap hTail I tests w hM (Eventually.of_forall hw) hLow
  have hApprox : Tendsto (fun ε ↦ realTestedCumulant (μ ε)
      (fun p ↦ Y ε p + ∫ x, T x*(φ.sample W ε p.1 x).re) k) cutoffFilter (𝓝 0) := by
    apply hMoving.congr'
    filter_upwards [coupling_eventually_pos_real_cutoff hstrength] with ε hg
    apply congrArg (fun G ↦ realTestedCumulant (μ ε) G k)
    funext p
    have hSum : (∑ i ∈ S ε, b i*((coupling strength ε : ℂ)⁻¹ *
        torusOperatorKernelCoeff (V ε 0 p) i.1 i.2)).re = Y ε p := by
      unfold b Y
      simp only [Finset.sum_mul,Complex.re_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Complex.re_sum,terminal_low_source_kernel_pair_eq_sum hm (pow_pos (hr ε) 2)]
      congr 1
      rw [Finset.mul_sum]
      unfold S
      calc
        _ = ∑ x ∈ terminalLowModes (pow_pos (hr ε) 2), ∑ y ∈ terminalLowModes (pow_pos (hr ε) 2),
            b₀ j (x,y)*((coupling strength ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε 0 p) x y) :=
          Finset.sum_product _ _ _
        _ = _ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by
            simp only [b₀,a,Prod.fst,Prod.snd]
            ring
    change physicalFiniteModeObservation (V ε) (coupling strength ε) (tests ε) (w ε) p =
      Y ε p + ∫ x, T x*(φ.sample W ε p.1 x).re
    unfold physicalFiniteModeObservation
    rw [Fintype.sum_sum_type]
    change physicalFiniteModeObservation (V ε) (coupling strength ε) (physicalFiniteComplexComponent 0 (s := S ε))
      (physicalFiniteComplexWeight b) p + _ = _
    rw [physicalFiniteModeObservation_complexWeight,hSum]
    congr 1
    rw [integral_canonicalTerminalNoiseDirectionTest_eq_modeObservation φ W ε hg.ne' t p.1]
    rfl
  change Tendsto (fun ε ↦ realTestedCumulant (μ ε) (fun p ↦ Y ε p+W.evaluate ℓ p.1) k) cutoffFilter (𝓝 0)
  obtain ⟨K,hK⟩ := exists_lipschitzWith_canonicalTerminalNoiseDirectionTest t
  let B₀ := ∑ j, ((1+δ⁻¹)*(1+m⁻¹)^2)*strength⁻¹*‖torusInitialDataL2 (F j)‖^2
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hGapBound := eventually_physical_terminal_normalized_low_pairing_ae_bound hm hδ hstrength hBclamp
    φ W n q counterterm hGap
  have hBY : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂μ ε, |Y ε p| ≤ B₀*logCutoff ε := by
    filter_upwards [hGapBound] with ε hE
    filter_upwards [hE] with p hp
    unfold Y B₀
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hp (torusInitialDataL2 (F j)))
  have hYm (ε : ℝ) : Measurable (Y ε) :=
    Finset.measurable_sum _ fun j _ ↦ Complex.continuous_re.measurable.comp
      ((measurable_kernelPair
        (fun v ↦ measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp
          strength ε (counterterm ε) (q ε) 0 v) (u ε j) (u ε j)).const_mul _)
  have hPres (ε : ℝ) : MeasurePreserving (Prod.fst : Ω × (Fin (n ε) → UnitTorusCandidate) → Ω) (μ ε) P := by
    let ν (i : Fin (n ε)) := poissonCandidates unitTorusMarkedCentreLaw ((q ε i).poissonRate (logCutoff ε))
    letI : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
    refine ⟨measurable_fst,?_⟩
    change (P.prod (Measure.pi ν)).map Prod.fst = P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hDiff := tendsto_testedCumulant_mollified_actual_noise_test_sub_original_varying_measure
    φ W μ (fun _ ↦ Prod.fst) hPres T hK k (by omega) Y hYm hB₀ 1
    (by simpa only [pow_one] using hBY)
  have hTarget := hApprox.sub hDiff
  simpa only [sub_sub_cancel,sub_zero] using hTarget

end
end FixedMass
