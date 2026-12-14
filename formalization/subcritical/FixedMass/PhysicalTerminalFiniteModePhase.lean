import FixedMass.PhysicalTerminalFiniteModeTests
import FixedMass.PhysicalCumulantJumpPointwise
import FixedMass.ScreeningSupply
import FixedMass.Law

/-! Gaussian characteristic functions of the terminal physical finite-mode
observations on the common white-noise and Poisson probability space. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalFiniteModePhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω Ξ J ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype J] [Inhabited J]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ}

omit [IsProbabilityMeasure P] in
theorem realTestedCumulant_comp_measurePreserving {f : Ξ → Ω}
    (hf : MeasurePreserving f Q P) (Y : Ω → ℝ) (hY : Measurable Y) (k : ℕ) :
    realTestedCumulant Q (Y ∘ f) k = realTestedCumulant P Y k := by
  apply Complex.ofReal_injective
  rw [realTestedCumulant_ofReal,realTestedCumulant_ofReal]
  exact uvOrderedCumulant_comp_measurePreserving hf (fun _ : Fin k ↦ fun x ↦ (Y x : ℂ))
    (fun _ ↦ Complex.continuous_ofReal.measurable.comp hY)

omit [IsProbabilityMeasure P] in
theorem testedCharacteristic_comp_measurePreserving {f : Ξ → Ω}
    (hf : MeasurePreserving f Q P) (Y : Ω → ℝ) (hY : Measurable Y) (t : ℝ) :
    testedCharacteristic Q (Y ∘ f) t = testedCharacteristic P Y t := by
  have hM : Measurable (fun x ↦ Complex.exp (((t * Y x : ℝ) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hY.const_mul t)).mul_const Complex.I)
  have h := integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hM.aestronglyMeasurable)
  rw [hf.map_eq] at h
  exact h.symm

omit [IsProbabilityMeasure P] in
theorem testedCharacteristic_add_const (Y : Ω → ℝ) (b t : ℝ) :
    testedCharacteristic P (fun ω ↦ Y ω + b) t =
      Complex.exp (((t*b : ℝ) : ℂ)*Complex.I) * testedCharacteristic P Y t := by
  unfold testedCharacteristic
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ω ↦ by
    change Complex.exp (((t*(Y ω+b) : ℝ) : ℂ)*Complex.I) =
      Complex.exp (((t*b : ℝ) : ℂ)*Complex.I) * Complex.exp (((t*Y ω : ℝ) : ℂ)*Complex.I)
    rw [← Complex.exp_add, mul_add t, Complex.ofReal_add]
    congr 1
    ring

omit [IsProbabilityMeasure P] in
theorem tendsto_testedCharacteristic_of_centered_shift
    {l : Filter ι} (Y : ι → Ω → ℝ) (b : ι → ℝ) (t : ℝ) (z : ℂ)
    (hB : Tendsto b l (𝓝 0))
    (hPhase : Tendsto (fun i ↦ testedCharacteristic P (fun ω ↦ Y i ω - b i) t) l (𝓝 z)) :
    Tendsto (fun i ↦ testedCharacteristic P (Y i) t) l (𝓝 z) := by
  have hC : Continuous (fun x : ℝ ↦ Complex.exp (((t*x : ℝ) : ℂ)*Complex.I)) := by fun_prop
  have h := (hC.continuousAt.tendsto.comp hB).mul hPhase
  simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul] at h
  refine h.congr fun i ↦ ?_
  exact (testedCharacteristic_add_const (P := P) (fun ω ↦ Y i ω - b i) (b i) t).symm.trans
    (congrArg (fun Z ↦ testedCharacteristic P Z t) (funext fun ω ↦ sub_add_cancel _ _))

theorem tendsto_testedCharacteristic_of_eventual_actual_cumulants
    {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → Ω → ℝ} {v : ℝ}
    (hY : ∀ i, Measurable (Y i))
    (hPow : ∀ᶠ i in l, ∀ n, Integrable (fun ω ↦ Y i ω ^ n) P)
    (hFirst : Tendsto (fun i ↦ realTestedCumulant P (Y i) 1) l (𝓝 0))
    (hSecond : Tendsto (fun i ↦ realTestedCumulant P (Y i) 2) l (𝓝 v))
    (hHigher : ∀ k ≥ 3, Tendsto (fun i ↦ realTestedCumulant P (Y i) k) l (𝓝 0))
    (t : ℝ) :
    Tendsto (fun i ↦ testedCharacteristic P (Y i) t) l (𝓝 (centeredGaussianChar v t)) := by
  classical
  let Z (i : ι) := if ∀ n : ℕ, Integrable (fun ω ↦ Y i ω^n) P then Y i else fun _ ↦ 0
  have hZ (i : ι) : Measurable (Z i) := by unfold Z; split <;> first | exact hY i | exact measurable_const
  have hMom (i : ι) (n : ℕ) : Integrable (fun ω ↦ Z i ω^n) P := by
    unfold Z
    split
    · rename_i h
      exact h n
    · exact integrable_const _
  have hEq : Z =ᶠ[l] Y := hPow.mono fun i h ↦ if_pos h
  have hC (k : ℕ) : (fun i ↦ realTestedCumulant P (Y i) k) =ᶠ[l]
      fun i ↦ realTestedCumulant P (Z i) k := hEq.symm.mono fun _ h ↦ congrArg (fun X ↦ realTestedCumulant P X k) h
  have h := tendsto_testedCharacteristic_of_actual_cumulants hZ hMom
    (hFirst.congr' (hC 1)) (hSecond.congr' (hC 2)) (fun k hk ↦ (hHigher k hk).congr' (hC k)) t
  exact h.congr' (hEq.mono fun _ h ↦ congrArg (fun X ↦ testedCharacteristic P X t) h)

theorem measurable_physicalFiniteModeObservation
    (V : Fin 2 → Ω → UnitTorusOperator) (g : ℝ) (tests : J → PhysicalFourierComponent) (w : J → ℝ)
    (hV : ∀ i f, Measurable (fun p ↦ V i p f)) :
    Measurable (physicalFiniteModeObservation V g tests w) := by
  apply Finset.measurable_sum
  intro j _
  apply measurable_const.mul
  let u := tests j
  have hA : Measurable (fun p ↦ torusOperatorKernelCoeff (V u.species p) u.leftMode u.rightMode) :=
    measurable_kernelPair (hV u.species) (torusOperatorMode 1 u.leftMode) (torusOperatorMode 1 u.rightMode)
  have hZ : Measurable (fun p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V u.species p) u.leftMode u.rightMode) :=
    measurable_const.mul hA
  change Measurable (fun p ↦ modeComponentValue u.isImag
    ((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V u.species p) u.leftMode u.rightMode))
  cases h : u.isImag
  · exact Complex.continuous_re.measurable.comp hZ
  · exact Complex.continuous_im.measurable.comp hZ

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_finiteMode_characteristic_of_first_second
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
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (v t : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let X (ε : ℝ) := physicalFiniteModeObservation (V ε) (coupling strength ε) tests w
    Tendsto (fun ε ↦ realTestedCumulant (μ ε) (X ε) 1) cutoffFilter (𝓝 0) →
    Tendsto (fun ε ↦ realTestedCumulant (μ ε) (X ε) 2) cutoffFilter (𝓝 v) →
    Tendsto (fun ε ↦ testedCharacteristic (μ ε) (X ε) t) cutoffFilter (𝓝 (centeredGaussianChar v t)) := by
  intro μ r hr V X hFirst hSecond
  let Q := P.prod (screeningSupply logCutoff q)
  let Ψ (ε : ℝ) (p : Ω × (∀ i : ℝ, Fin (n i) → UnitTorusCandidate)) := (p.1,p.2 ε)
  let Z (ε : ℝ) := X ε ∘ Ψ ε
  have hΨ (ε : ℝ) : MeasurePreserving (Ψ ε) Q (μ ε) :=
    measurePreserving_screeningSupply_projection logCutoff q P ε
  have hVMeas (ε : ℝ) (i : Fin 2) (f : UnitTorusL2) : Measurable (fun p ↦ V ε i p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp strength ε (counterterm ε) (q ε) i f
  have hX (ε : ℝ) : Measurable (X ε) := measurable_physicalFiniteModeObservation (V ε) _ tests w (hVMeas ε)
  have hZ (ε : ℝ) : Measurable (Z ε) := (hX ε).comp (hΨ ε).measurable
  have hC (ε : ℝ) (j : ℕ) : realTestedCumulant Q (Z ε) j = realTestedCumulant (μ ε) (X ε) j :=
    realTestedCumulant_comp_measurePreserving (hΨ ε) (X ε) (hX ε) j
  have hHigher (k : ℕ) (hk : 3 ≤ k) : Tendsto (fun ε ↦ realTestedCumulant Q (Z ε) k) cutoffFilter (𝓝 0) := by
    simpa only [hC] using tendsto_physical_terminal_finiteModeObservation_higherCumulant hm hδ hα hα₁ hA hc
      hstrength hBclamp hk₀ k hk tests w φ W n q counterterm hReach hGap hTail
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hMom : ∀ᶠ ε in cutoffFilter, ∀ j, Integrable (fun p ↦ Z ε p ^ j) Q := by
    filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin] with ε hGap' hπ' hSmall' hε
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [integrable_const]
    let ht := mul_pos hα (sq_pos_of_pos (hr ε))
    letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
    have hConj : ∀ᵐ p ∂μ ε, ∀ i f,
        unitTorusL2Conjugation (V ε i p f) = V ε i p (unitTorusL2Conjugation f) :=
      hGap'.mono fun p hp i f ↦ physicalMixedVZOperators_conjugation_commutes φ W hm hδ (hr ε) hBclamp
        strength ε (counterterm ε) (q ε) p i f hp
    have hLp (i : Fin 2) : MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
        physicalHeatSmoothedKernel ht (V ε i z.2) z.1) j (((volume : Measure UnitTorus).prod volume).prod (μ ε)) := by
      let b (_ : Fin j) := decide (i = 1)
      have hb : physicalMixedSlotChoice b ⟨0,hj⟩ = i := by
        unfold physicalMixedSlotChoice b
        fin_cases i <;> decide
      obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα (hr ε) hBclamp hε
        (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) b
        (by simpa only [Fintype.card_fin] using hj) hGap'
      have hLp' := hLp ⟨0,hj⟩
      simpa only [Fintype.card_fin,Function.comp_apply,hb,ht,V,r] using hLp'
    have hI := integrable_physicalFiniteModeObservation_pow (g := coupling strength ε) ht (V ε) tests w j hConj hLp
    exact ((hΨ ε).integrable_comp hI.aestronglyMeasurable).2 hI
  letI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.prod (screeningSupply logCutoff q)))
  have h := tendsto_testedCharacteristic_of_eventual_actual_cumulants (P := Q) hZ hMom
    (by simpa only [hC] using hFirst) (by simpa only [hC] using hSecond) hHigher t
  refine h.congr fun ε ↦ ?_
  exact testedCharacteristic_comp_measurePreserving (hΨ ε) (X ε) (hX ε) t

end FixedMass
