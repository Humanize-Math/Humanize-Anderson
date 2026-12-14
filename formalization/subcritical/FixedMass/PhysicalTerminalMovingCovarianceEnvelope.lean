import FixedMass.PhysicalTerminalCovarianceAssembly
import FixedMass.PhysicalTerminalMovingModeCumulants

/-! The terminal relative first moment controls the covariance entries
uniformly over the growing low-frequency window. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingCovarianceEnvelope_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem norm_normalized_modeCovariance_heat_sub_diagonal_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t g : ℝ} (ht : 0 < t) (k l : Fin 2 → Grid 4) (e : Fin 2 × Bool ≃ Fin 4)
    (V : Fin 2 → Ω → UnitTorusOperator)
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P))
    (hMeas : Measurable (physicalHeatCumulant P ht V))
    (hI : Integrable (physicalHeatCumulant P ht V))
    (hSta : ∀ a z, physicalHeatCumulant P ht V ((a + ·) ∘ z) = physicalHeatCumulant P ht V z)
    (hMoment : Integrable (fun z : Fin 3 → UnitTorus ↦ ‖physicalRelativeCumulant P ht V e z‖ * ∑ i, ‖z i‖)) :
    let F := physicalRelativeCumulant P ht V e
    let S := ∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)
    let N := uvOrderedCumulant P (fun i p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V i p) (k i) (l i))
    let D := if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0
    ‖S*N - ((∫ z, F z) / (g : ℂ)^2)*D‖ ≤
      (torusCovarianceEndpointLipschitzConstant k l : ℝ) *
        ((g^2)⁻¹ * ∫ z : Fin 3 → UnitTorus, ‖F z‖ * ∑ i, ‖z i‖) := by
  intro F S N D
  have h := norm_physicalModeCovariance_sub_diagonal_le k l e ht V hLp hMeas hI hSta hMoment
  rw [integral_torusCovarianceEndpointTest_diag] at h
  let Z := uvOrderedCumulant P (fun i p ↦ torusOperatorKernelCoeff (V i p) (k i) (l i))
  have hN : N = ((g : ℂ)^2)⁻¹ * Z := by
    simp only [N, uvOrderedCumulant_mul_slots,Finset.prod_const, Finset.card_univ,Fintype.card_fin,inv_pow,Z]
  have hEq : S*N - ((∫ z, F z) / (g : ℂ)^2)*D =
      ((g : ℂ)^2)⁻¹ * (S*Z - (∫ z, F z)*D) := by
    rw [hN]
    ring
  rw [hEq,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_eq_abs,← abs_pow,
    abs_of_nonneg (sq_nonneg g)]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg g))

set_option maxHeartbeats 2100000 in
theorem eventually_uniform_physical_terminal_lowModeCovariance_of_constant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4) (isNoise : Fin 2 → Bool)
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
        ENNReal.ofReal (Real.exp (-(c*L*z^2)))) (v : ℂ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε) ∘ physicalMixedSlotChoice isNoise
    let g (ε : ℝ) := coupling strength ε
    let C (ε : ℝ) (k l : Fin 2 → Grid 4) := uvOrderedCumulant (μ ε)
      (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε i p) (k i) (l i))
    Tendsto (fun ε ↦ C ε 0 0) cutoffFilter (𝓝 v) →
    ∀ᶠ ε in cutoffFilter, ∀ k l : Fin 2 → Grid 4,
      (∀ i, k i ∈ terminalLowModes (pow_pos (hr ε) 2)) →
      (∀ i, l i ∈ terminalLowModes (pow_pos (hr ε) 2)) →
      ‖C ε k l‖ ≤ Real.exp (4*α) * (‖v‖+1+(torusCovarianceEndpointLipschitzConstant 0 0 : ℝ) +
        (torusCovarianceEndpointLipschitzConstant k l : ℝ)) := by
  intro μ r hr V g C hVar
  obtain ⟨B,_hB,hMom⟩ := exists_physical_terminal_relative_covariance_firstMoment_of_rough
    hm hδ hα hα₁ hA hc hstrength hBclamp hk₀ e isNoise φ W n q counterterm hReach hGap hTail
  have hRate := (tendsto_terminalRadius_single_log_weight (2*k₀+20)).const_mul B
  rw [mul_zero] at hRate
  have hπT : Tendsto (fun ε ↦ 2*Real.pi*(r ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2*Real.pi)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  filter_upwards [hGap,hMom,hRate.eventually_le_const zero_lt_one,hπT.eventually_le_const zero_lt_one,
    hT.eventually_le_const zero_lt_one,self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    coupling_eventually_pos_real_cutoff hstrength,(Metric.tendsto_nhds.mp hVar) 1 zero_lt_one]
    with ε hGap' hMom' hRate' hπ' hSmall' hε hg hVar'
  intro k l hk hl
  letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
  let ht := mul_pos hα (sq_pos_of_pos (hr ε))
  let F := physicalRelativeCumulant (μ ε) ht (V ε) e
  let M := (g ε ^2)⁻¹ * ∫ z : Fin 3 → UnitTorus, ‖F z‖ * ∑ i, ‖z i‖
  let mass := (∫ z, F z) / (g ε : ℂ)^2
  let S (a b : Fin 2 → Grid 4) := ∏ i,
    conj (torusHeatSymbol 1 (α*(r ε)^2) (a i)) * torusHeatSymbol 1 (α*(r ε)^2) (b i)
  let D (a b : Fin 2 → Grid 4) := if b 0+b 1 = a 0+a 1 then (1 : ℂ) else 0
  let L (a b : Fin 2 → Grid 4) := (torusCovarianceEndpointLipschitzConstant a b : ℝ)
  have hM : M ≤ 1 := by
    refine le_trans ?_ hRate'
    have h := mul_le_mul_of_nonneg_left hMom'.2 (inv_nonneg.mpr (sq_nonneg (g ε)))
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hg.ne'),one_mul] at h
    exact h
  have hV (i : Fin 2) (f : UnitTorusL2) : Measurable (fun p ↦ V ε i p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp strength ε (counterterm ε)
      (q ε) (physicalMixedSlotChoice isNoise i) f
  obtain ⟨hLp,hI,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα (hr ε) hBclamp hε
    (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) isNoise
    (by simp : 0 < Fintype.card (Fin 2)) hGap'
  have hSta (a : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant (μ ε) ht (V ε) ((a + ·) ∘ z) = physicalHeatCumulant (μ ε) ht (V ε) z :=
    physicalMixedVZCumulant_translate_slots ht φ W m ((r ε)^2) hm (pow_pos (hr ε) 2) hBclamp hε
      strength (counterterm ε) (logCutoff ε) (q ε) (physicalMixedSlotChoice isNoise) z a
  have hDiff (a b : Fin 2 → Grid 4) : ‖S a b*C ε a b-mass*D a b‖ ≤ L a b := by
    have h := norm_normalized_modeCovariance_heat_sub_diagonal_le (g := g ε) ht a b e (V ε)
      (by simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp)
      (measurable_physicalHeatCumulant (μ ε) ht (V ε) hV) hI hSta hMom'.1
    have hL : 0 ≤ L a b := NNReal.coe_nonneg _
    exact h.trans ((mul_le_mul_of_nonneg_left hM hL).trans_eq (mul_one _))
  have hSZ : S 0 0 = 1 := by simp [S,torusHeatSymbol,squareSum,periodicFrequency,gridPoint]
  have hDZ : D 0 0 = 1 := if_pos rfl
  have hMass : ‖mass‖ ≤ ‖v‖+1+L 0 0 := by
    have h := hDiff 0 0
    rw [hSZ,hDZ,one_mul,mul_one,norm_sub_rev] at h
    have hB := (norm_sub_norm_le (C ε 0 0) v).trans (by simpa only [dist_eq_norm] using hVar'.le)
    linarith only [norm_sub_norm_le mass (C ε 0 0),h,hB]
  have hD (a b : Fin 2 → Grid 4) : ‖D a b‖ ≤ 1 := by unfold D; split <;> simp
  have hProduct : ‖S k l*C ε k l‖ ≤ ‖v‖+1+L 0 0+L k l := by
    have hN := (norm_sub_norm_le _ (mass*D k l)).trans (hDiff k l)
    have hMD : ‖mass*D k l‖ ≤ ‖mass‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hD k l)
    linarith only [hN,hMD,hMass]
  have hS : S k l ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hEq : C ε k l = (S k l)⁻¹*(S k l*C ε k l) := by rw [← mul_assoc,inv_mul_cancel₀ hS,one_mul]
  rw [hEq,norm_mul]
  have hInv := norm_inverse_product_low_heatSymbols_le hα.le (pow_pos (hr ε) 2) k l hk hl
  have hC : ‖(S k l)⁻¹‖ ≤ Real.exp (4*α) := by
    convert hInv using 2
    simp only [Fintype.card_fin,Nat.cast_ofNat]
    ring
  exact mul_le_mul hC hProduct (norm_nonneg _) (Real.exp_nonneg _)

end
end FixedMass
