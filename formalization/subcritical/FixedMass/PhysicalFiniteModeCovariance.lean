import FixedMass.PhysicalTerminalFiniteModePhase

/-! The tested second cumulant as the exact sum of fixed complex
Fourier covariances. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalFiniteModeCovariance_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω J ι : Type*} [MeasurableSpace Ω] [Fintype J] [Inhabited J]
  {P : Measure Ω} [IsProbabilityMeasure P]

def physicalFourierSignArray (tests : J → PhysicalFourierComponent) (a : Fin 2 → J) (b : Fin 2 → Fin 2)
    (i : Fin 2) : Grid 4 × Grid 4 :=
  (modeComponentSign (tests (a i)).leftMode (b i), modeComponentSign (tests (a i)).rightMode (b i))

def physicalFourierSignWeight (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (a : Fin 2 → J) (b : Fin 2 → Fin 2) : ℂ :=
  (∏ i, (w (a i) : ℂ)) * (∏ i, modeComponentCoeff (tests (a i)).isImag (b i))

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem realTestedCumulant_two_physicalFiniteModeObservation_eq {t g : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator) (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (hV : ∀ᵐ p ∂P, ∀ i f, unitTorusL2Conjugation (V i p f) = V i p (unitTorusL2Conjugation f))
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      2 (((volume : Measure UnitTorus).prod volume).prod P)) :
    (realTestedCumulant P (physicalFiniteModeObservation V g tests w) 2 : ℂ) =
      ∑ a : Fin 2 → J, ∑ b : Fin 2 → Fin 2, physicalFourierSignWeight tests w a b *
        uvOrderedCumulant P (fun i p ↦ (g : ℂ)⁻¹ *
          torusOperatorKernelCoeff (V (tests (a i)).species p)
            (physicalFourierSignArray tests a b i).1 (physicalFourierSignArray tests a b i).2) := by
  rw [realTestedCumulant_physicalFiniteModeObservation_eq ht V tests w 2 hV hLp]
  apply Finset.sum_congr rfl
  intro a _
  let U (i : Fin 2) := V (tests (a i)).species
  have hU : ∀ᵐ p ∂P, ∀ i f, unitTorusL2Conjugation (U i p f) = U i p (unitTorusL2Conjugation f) :=
    hV.mono fun p hp i f ↦ hp (tests (a i)).species f
  have hLp' (i : Fin 2) : MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (U i z.2) z.1)
      (Fintype.card (Fin 2)) (((volume : Measure UnitTorus).prod volume).prod P) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp (tests (a i)).species
  unfold physicalFourierComponentValue
  rw [uvOrderedCumulant_physicalModeComponents_eq ht U (fun i ↦ (tests (a i)).leftMode)
    (fun i ↦ (tests (a i)).rightMode) (fun i ↦ (tests (a i)).isImag) hU hLp', Finset.mul_sum]
  apply Finset.sum_congr (by ext; simp)
  intro b _
  simp only [physicalFourierSignWeight, physicalFourierSignArray, U, mul_assoc]

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem tendsto_physicalFiniteModeObservation_second_of_fourier
    {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)] (μ : ∀ i, Measure (Ξ i)) [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} (t g : ι → ℝ) (ht : ∀ i, 0 < t i)
    (V : ∀ i, Fin 2 → Ξ i → UnitTorusOperator) (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (hV : ∀ᶠ i in l, ∀ᵐ p ∂μ i, ∀ j f, unitTorusL2Conjugation (V i j p f) = V i j p (unitTorusL2Conjugation f))
    (hLp : ∀ᶠ i in l, ∀ j,
      MemLp (fun z : (UnitTorus × UnitTorus) × Ξ i ↦ physicalHeatSmoothedKernel (ht i) (V i j z.2) z.1)
        2 (((volume : Measure UnitTorus).prod volume).prod (μ i)))
    (C : (Fin 2 → J) → (Fin 2 → Fin 2) → ℂ)
    (hC : ∀ a b, Tendsto (fun i ↦ uvOrderedCumulant (μ i) (fun j p ↦ (g i : ℂ)⁻¹ *
      torusOperatorKernelCoeff (V i (tests (a j)).species p)
        (physicalFourierSignArray tests a b j).1 (physicalFourierSignArray tests a b j).2)) l (𝓝 (C a b))) :
    Tendsto (fun i ↦ realTestedCumulant (μ i) (physicalFiniteModeObservation (V i) (g i) tests w) 2) l
      (𝓝 (∑ a : Fin 2 → J, ∑ b : Fin 2 → Fin 2, physicalFourierSignWeight tests w a b * C a b).re) := by
  have h := tendsto_finset_sum (Finset.univ : Finset (Fin 2 → J)) fun a _ ↦
    tendsto_finset_sum (Finset.univ : Finset (Fin 2 → Fin 2)) fun b _ ↦
      (hC a b).const_mul (physicalFourierSignWeight tests w a b)
  refine (Complex.continuous_re.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [hV,hLp] with i hVi hLpi
  exact (congrArg Complex.re (realTestedCumulant_two_physicalFiniteModeObservation_eq
    (g := g i) (ht i) (V i) tests w hVi hLpi)).symm

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_finiteMode_characteristic_of_fourierCovariances
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε * φ.radius ≤ A * terminalPhysicalRadius ε)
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
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (t : ℝ)
    (C : (Fin 2 → J) → (Fin 2 → Fin 2) → ℂ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let g (ε : ℝ) := coupling strength ε
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let X (ε : ℝ) := physicalFiniteModeObservation (V ε) (g ε) tests w
    Tendsto (fun ε ↦ realTestedCumulant (μ ε) (X ε) 1) cutoffFilter (𝓝 0) →
    (∀ a b, Tendsto (fun ε ↦ uvOrderedCumulant (μ ε) (fun j p ↦ (g ε : ℂ)⁻¹ *
      torusOperatorKernelCoeff (V ε (tests (a j)).species p)
        (physicalFourierSignArray tests a b j).1 (physicalFourierSignArray tests a b j).2)) cutoffFilter (𝓝 (C a b))) →
    Tendsto (fun ε ↦ testedCharacteristic (μ ε) (X ε) t) cutoffFilter
      (𝓝 (centeredGaussianChar
        (∑ a : Fin 2 → J, ∑ b : Fin 2 → Fin 2, physicalFourierSignWeight tests w a b * C a b).re t)) := by
  intro μ r hr g V X hFirst hC
  let ht (ε : ℝ) := mul_pos hα (sq_pos_of_pos (hr ε))
  haveI : ∀ ε, IsProbabilityMeasure (μ ε) := fun ε ↦ physicalScreeningProductLaw_isProbabilityMeasure P _ _
  have hConj : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂μ ε, ∀ i f,
      unitTorusL2Conjugation (V ε i p f) = V ε i p (unitTorusL2Conjugation f) :=
    hGap.mono fun ε hε ↦ hε.mono fun p hp i f ↦
      physicalMixedVZOperators_conjugation_commutes φ W hm hδ (hr ε) hBclamp strength ε (counterterm ε)
        (q ε) p i f hp
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hLp : ∀ᶠ ε in cutoffFilter, ∀ i,
      MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
        physicalHeatSmoothedKernel (ht ε) (V ε i z.2) z.1) 2 (((volume : Measure UnitTorus).prod volume).prod (μ ε)) := by
    filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin] with ε hGap' hπ' hSmall' hε
    intro i
    let b (_ : Fin 2) := decide (i = 1)
    have hb : physicalMixedSlotChoice b 0 = i := by
      unfold physicalMixedSlotChoice b
      fin_cases i <;> decide
    obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα (hr ε) hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) b
      (by simp : 0 < Fintype.card (Fin 2)) hGap'
    simpa only [Fintype.card_fin,Nat.cast_ofNat,Function.comp_apply,hb,ht,V,r] using hLp 0
  have hSecond := tendsto_physicalFiniteModeObservation_second_of_fourier μ
    (fun ε ↦ α*(r ε)^2) g ht V tests w hConj hLp C hC
  exact tendsto_physical_terminal_finiteMode_characteristic_of_first_second hm hδ hα hα₁ hA hc
    hstrength hBclamp hk₀ tests w φ W n q counterterm hReach hGap hTail _ t hFirst hSecond

end FixedMass
