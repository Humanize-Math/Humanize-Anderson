import FixedMass.PhysicalTerminalMovingCovarianceEnvelope
import FixedMass.PhysicalTerminalMovingCovarianceDominated
import FixedMass.PhysicalTerminalMovingCovarianceSum

/-! Weighted moving-window terminal covariance from the ordinary and
marked masses of the physical terminal operator. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingModeCovariance_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3300000 in
theorem tendsto_physical_terminal_movingModeObservation_second_of_masses
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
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
    (s : ℝ → Finset J) (tests : J → PhysicalFourierComponent) (w : J → ℝ) [∀ ε, Inhabited ↥(s ε)]
    (hCover : ∀ j, ∀ᶠ ε in cutoffFilter, j ∈ s ε)
    (hLow : ∀ᶠ ε in cutoffFilter, ∀ j ∈ s ε,
      (tests j).leftMode ∈ terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2) ∧
      (tests j).rightMode ∈ terminalLowModes (pow_pos (terminalPhysicalRadius_pos ε) 2))
    (hSum : Summable (fun j ↦ |w j| * physicalFourierComponentWeight (tests j)))
    (ordinary : ℂ) (mixed : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let g (ε : ℝ) := coupling strength ε
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    let H (a : Fin 2 → J) (b : Fin 2 → Fin 2) := physicalTerminalModeCovarianceLimit ordinary mixed
      (tests (a 0)).species (tests (a 1)).species (fun i ↦ (physicalFourierSignArray tests a b i).1)
      (fun i ↦ (physicalFourierSignArray tests a b i).2)
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2) cutoffFilter (𝓝 ordinary) →
    Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 mixed) →
    Tendsto (fun ε ↦ realTestedCumulant (μ ε) (physicalFiniteModeObservation (V ε) (g ε)
      (tests ∘ (Subtype.val : ↥(s ε) → J)) (w ∘ Subtype.val)) 2) cutoffFilter
      (𝓝 (∑' z, physicalFourierCovarianceSummand tests w H z).re) := by
  classical
  intro μ r hr V g X F H hOrd hMixed
  let ht (ε : ℝ) := mul_pos hα (sq_pos_of_pos (hr ε))
  letI : ∀ ε, IsProbabilityMeasure (μ ε) := fun ε ↦ physicalScreeningProductLaw_isProbabilityMeasure P _ _
  have hC := tendsto_physical_terminal_FourierCovariance_of_masses hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ e φ W n q counterterm hReach hGap hTail ordinary mixed hOrd hMixed
  let C₀ (a : Fin 2 → Fin 2) := physicalTerminalModeCovarianceLimit ordinary mixed (a 0) (a 1) 0 0
  let D₀ := (∑ a : Fin 2 → Fin 2, ‖C₀ a‖) + 1 + (torusCovarianceEndpointLipschitzConstant 0 0 : ℝ)
  let C := Real.exp (4*α) * (D₀+16)
  let Wt (j : J) := physicalFourierComponentWeight (tests j)
  let B (j : J) := |w j| * Wt j
  let E (z : (J × J) × (Fin 2 → Fin 2)) := C*(B z.1.1*B z.1.2)
  have hWt (j : J) := one_le_physicalFourierComponentWeight (tests j)
  have hB (j : J) : 0 ≤ B j := mul_nonneg (abs_nonneg _) (zero_le_one.trans (hWt j))
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hE (z) : 0 ≤ E z := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (by positivity)) (mul_nonneg (hB _) (hB _))
  have hProd := hSum.mul_of_nonneg hSum hB hB
  have hOne : Summable (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) := (hasSum_fintype _).summable
  have hE' : Summable E := by
    have h := (hProd.mul_of_nonneg hOne (fun z ↦ mul_nonneg (hB z.1) (hB z.2)) (fun _ ↦ zero_le_one)).mul_left C
    simpa only [E,mul_one] using h
  have hUniform : ∀ᶠ ε in cutoffFilter, ∀ (a : Fin 2 → Fin 2) (k l : Fin 2 → Grid 4),
      (∀ i, k i ∈ terminalLowModes (pow_pos (hr ε) 2)) →
      (∀ i, l i ∈ terminalLowModes (pow_pos (hr ε) 2)) →
      ‖uvOrderedCumulant (μ ε) (fun i p ↦ (g ε : ℂ)⁻¹ *
        torusOperatorKernelCoeff (V ε (a i) p) (k i) (l i))‖ ≤ Real.exp (4*α) *
          (‖C₀ a‖+1+(torusCovarianceEndpointLipschitzConstant 0 0 : ℝ)+(torusCovarianceEndpointLipschitzConstant k l : ℝ)) := by
    apply eventually_all.2
    intro a
    let noise (i : Fin 2) := decide (a i = 1)
    have hA' (i : Fin 2) : physicalMixedSlotChoice noise i = a i := by
      by_cases hi : a i = 1
      · simp [physicalMixedSlotChoice,noise,hi]
      · have hi₀ : a i = 0 := by omega
        simp [physicalMixedSlotChoice,noise,hi,hi₀]
    have hF := eventually_uniform_physical_terminal_lowModeCovariance_of_constant hm hδ hα hα₁ hA hc hstrength
      hBclamp hk₀ e noise φ W n q counterterm hReach hGap hTail (C₀ a)
    have hZero := hC a 0 0
    exact (hF (by simpa only [Function.comp_apply,hA',V,r,hr,μ,g,C₀] using hZero)).mono fun _ he k l hk hl ↦
      by simpa only [Function.comp_apply,hA',V,r,hr,μ,g] using he k l hk hl
  have hConj : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂μ ε, ∀ i f,
      unitTorusL2Conjugation (V ε i p f) = V ε i p (unitTorusL2Conjugation f) :=
    hGap.mono fun ε hε ↦ hε.mono fun p hp i f ↦
      physicalMixedVZOperators_conjugation_commutes φ W hm hδ (hr ε) hBclamp strength ε (counterterm ε) (q ε) p i f hp
  have hπT : Tendsto (fun ε ↦ 2*Real.pi*(r ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2*Real.pi)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hLp : ∀ᶠ ε in cutoffFilter, ∀ i,
      MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
        physicalHeatSmoothedKernel (ht ε) (V ε i z.2) z.1) 2 (((volume : Measure UnitTorus).prod volume).prod (μ ε)) := by
    filter_upwards [hGap,hπT.eventually_le_const zero_lt_one,hT.eventually_le_const zero_lt_one,self_mem_nhdsWithin]
      with ε hGap' hπ' hSmall' hε
    intro i
    let b (_ : Fin 2) := decide (i = 1)
    have hb : physicalMixedSlotChoice b 0 = i := by
      unfold physicalMixedSlotChoice b
      fin_cases i <;> decide
    obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα (hr ε) hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) b
      (by simp : 0 < Fintype.card (Fin 2)) hGap'
    simpa only [Fintype.card_fin,Nat.cast_ofNat,Function.comp_apply,hb,ht,V,r] using hLp 0
  apply tendsto_physicalFiniteModeObservation_second_moving μ (fun ε ↦ α*(r ε)^2) g ht V s tests w hConj hLp H E
    (fun a b ↦ hC (fun i ↦ (tests (a i)).species) _ _) hCover hE hE'
  filter_upwards [hLow,hUniform] with ε hLow' hU
  intro z hz
  let a : Fin 2 → J := ![z.1.1,z.1.2]
  let k (i : Fin 2) := (physicalFourierSignArray tests a z.2 i).1
  let l (i : Fin 2) := (physicalFourierSignArray tests a z.2 i).2
  have ha (i : Fin 2) : a i ∈ s ε := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_product.mp hz).1
    fin_cases i
    · exact h₁
    · exact h₂
  have hK (i : Fin 2) : k i ∈ terminalLowModes (pow_pos (hr ε) 2) := by
    rw [mem_terminalLowModes]
    change (r ε)^2 * squareSum (periodicFrequency 1 (modeComponentSign (tests (a i)).leftMode (z.2 i))) ≤ 1
    rw [squareSum_periodicFrequency_modeComponentSign]
    exact (mem_terminalLowModes (pow_pos (hr ε) 2) _).1 (hLow' (a i) (ha i)).1
  have hL (i : Fin 2) : l i ∈ terminalLowModes (pow_pos (hr ε) 2) := by
    rw [mem_terminalLowModes]
    change (r ε)^2 * squareSum (periodicFrequency 1 (modeComponentSign (tests (a i)).rightMode (z.2 i))) ≤ 1
    rw [squareSum_periodicFrequency_modeComponentSign]
    exact (mem_terminalLowModes (pow_pos (hr ε) 2) _).1 (hLow' (a i) (ha i)).2
  let raw (a : Fin 2 → J) (b : Fin 2 → Fin 2) : ℂ :=
    uvOrderedCumulant (μ ε) (fun i p ↦ (g ε : ℂ)⁻¹ *
      torusOperatorKernelCoeff (V ε (tests (a i)).species p)
        (physicalFourierSignArray tests a b i).1 (physicalFourierSignArray tests a b i).2)
  change ‖physicalFourierCovarianceSummand tests w raw z‖ ≤ E z
  exact norm_physicalFourierCovarianceSummand_le_of_uniform tests w raw C₀ (Real.exp_nonneg (4*α)) z
    (hU (fun i ↦ (tests (a i)).species) k l hK hL)

end
end FixedMass

