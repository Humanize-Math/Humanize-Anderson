import FixedMass.PhysicalTerminalMixedComponentsRate
import FixedMass.PhysicalTerminalOrdinaryCovariance
import PAM4D.StochasticMomentCumulant

/-! Literal finite real linear combinations of physical fixed-mode tests. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalFiniteModeTests_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure PhysicalFourierComponent where
  species : Fin 2
  isImag : Bool
  leftMode : Grid 4
  rightMode : Grid 4

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Inhabited J] {P : Measure Ω}
  [IsProbabilityMeasure P]

def physicalFourierComponentValue (V : Fin 2 → Ω → UnitTorusOperator) (g : ℝ)
    (u : PhysicalFourierComponent) (p : Ω) : ℝ :=
  modeComponentValue u.isImag ((g : ℂ)⁻¹ * torusOperatorKernelCoeff (V u.species p) u.leftMode u.rightMode)

def physicalFiniteModeObservation (V : Fin 2 → Ω → UnitTorusOperator) (g : ℝ)
    (tests : J → PhysicalFourierComponent) (w : J → ℝ) (p : Ω) : ℝ :=
  ∑ j, w j * physicalFourierComponentValue V g (tests j) p

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem realTestedCumulant_physicalFiniteModeObservation_eq {t g : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator) (tests : J → PhysicalFourierComponent) (w : J → ℝ) (k : ℕ)
    (hV : ∀ᵐ p ∂P, ∀ i f, unitTorusL2Conjugation (V i p f) = V i p (unitTorusL2Conjugation f))
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      k (((volume : Measure UnitTorus).prod volume).prod P)) :
    (realTestedCumulant P (physicalFiniteModeObservation V g tests w) k : ℂ) =
      ∑ a : Fin k → J, (∏ i, (w (a i) : ℂ)) *
        uvOrderedCumulant P (fun i p ↦ (physicalFourierComponentValue V g (tests (a i)) p : ℂ)) := by
  let Z (j : J) (p : Ω) := (physicalFourierComponentValue V g (tests j) p : ℂ)
  let X (_ : Fin k) (j : J) (p : Ω) := (w j : ℂ) * Z j p
  have hBlock (a : Fin k → J) (p : Setoid (Fin k)) (b : Quotient p) :
      Integrable (fun ω ↦ ∏ i : UVDependentBlock p b, X i.1 (a i.1) ω) P := by
    let U (i : Fin k) := V (tests (a i)).species
    have hU : ∀ᵐ ω ∂P, ∀ i f, unitTorusL2Conjugation (U i ω f) = U i ω (unitTorusL2Conjugation f) :=
      hV.mono fun ω h i f ↦ h (tests (a i)).species f
    exact integrable_physicalModeComponents_block ht U (fun i ↦ (tests (a i)).leftMode)
      (fun i ↦ (tests (a i)).rightMode) (fun i ↦ (tests (a i)).isImag) hU
      (fun i ↦ by simpa only [Fintype.card_fin] using hLp (tests (a i)).species) p b (fun i ↦ w (a i))
  rw [realTestedCumulant_ofReal]
  have hEq : (fun (_ : Fin k) p ↦ (physicalFiniteModeObservation V g tests w p : ℂ)) =
      fun i p ↦ ∑ j : J, X i j p := by
    funext i p
    simp only [physicalFiniteModeObservation, Complex.ofReal_sum, Complex.ofReal_mul, X, Z]
  rw [hEq,uvOrderedCumulant_sum_choices X hBlock]
  apply Finset.sum_congr (by ext; simp)
  intro a _
  simp only [X,Z,uvOrderedCumulant_mul_slots]

open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem integrable_physicalFiniteModeObservation_pow {t g : ℝ} (ht : 0 < t)
    (V : Fin 2 → Ω → UnitTorusOperator) (tests : J → PhysicalFourierComponent) (w : J → ℝ) (k : ℕ)
    (hV : ∀ᵐ p ∂P, ∀ i f, unitTorusL2Conjugation (V i p f) = V i p (unitTorusL2Conjugation f))
    (hLp : ∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (V i z.2) z.1)
      k (((volume : Measure UnitTorus).prod volume).prod P)) :
    Integrable (fun p ↦ physicalFiniteModeObservation V g tests w p ^ k) P := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [integrable_const]
  let p : Setoid (Fin k) := ⊤
  let b : Quotient p := Quotient.mk p ⟨0,hk⟩
  let E : UVDependentBlock p b ≃ Fin k := Equiv.subtypeUnivEquiv fun i ↦ by
    apply Quotient.sound
    trivial
  let U (i : Fin k) (j : J) := V (tests j).species
  let Y (j : J) (ω : Ω) := (w j : ℂ) * (physicalFourierComponentValue V g (tests j) ω : ℂ)
  have hI (a : Fin k → J) : Integrable (fun ω ↦ ∏ i : Fin k, Y (a i) ω) P := by
    let A (i : Fin k) := U i (a i)
    have hA : ∀ᵐ ω ∂P, ∀ i f, unitTorusL2Conjugation (A i ω f) = A i ω (unitTorusL2Conjugation f) :=
      hV.mono fun ω h i f ↦ h (tests (a i)).species f
    have h := integrable_physicalModeComponents_block (g := g) ht A (fun i ↦ (tests (a i)).leftMode)
      (fun i ↦ (tests (a i)).rightMode) (fun i ↦ (tests (a i)).isImag) hA
      (fun i ↦ by simpa only [Fintype.card_fin] using hLp (tests (a i)).species) p b (fun i ↦ w (a i))
    refine h.congr (ae_of_all _ fun ω ↦ ?_)
    exact E.prod_comp (fun i ↦ Y (a i) ω)
  have hSum := integrable_finset_sum (Finset.univ : Finset (Fin k → J)) fun a _ ↦ hI a
  have hEq (ω : Ω) : (∑ a : Fin k → J, ∏ i : Fin k, Y (a i) ω) =
      (physicalFiniteModeObservation V g tests w ω ^ k : ℝ) := by
    calc
      _ = ∏ _i : Fin k, ∑ j, Y j ω :=
        (Fintype.prod_sum (κ := fun _ : Fin k ↦ J) (fun _ j ↦ Y j ω)).symm
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,Complex.ofReal_pow,
          physicalFiniteModeObservation,Complex.ofReal_sum,Complex.ofReal_mul,Y]
  have h := hSum.congr (ae_of_all _ hEq)
  exact h.re

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_finiteModeObservation_higherCumulant
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀) (k : ℕ) (hk : 3 ≤ k)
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
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) :
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      realTestedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (physicalFiniteModeObservation V (coupling strength ε) tests w) k) cutoffFilter (𝓝 0) := by
  classical
  let V (ε : ℝ) := physicalMixedVZOperators φ W m ((terminalPhysicalRadius ε)^2) hm
    (pow_pos (terminalPhysicalRadius_pos ε) 2) hBclamp strength ε (counterterm ε) (q ε)
  let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  let g (ε : ℝ) := coupling strength ε
  let Y (a : Fin k → J) (ε : ℝ) := uvOrderedCumulant (μ ε)
    (fun i p ↦ (physicalFourierComponentValue (V ε) (g ε) (tests (a i)) p : ℂ))
  let C (a : Fin k → J) := ∏ i, (w (a i) : ℂ)
  let e : Fin k × Bool ≃ Fin ((2*k-1)+1) := Fintype.equivOfCardEq (by simp; omega)
  have hY (a : Fin k → J) : Tendsto (Y a) cutoffFilter (𝓝 0) := by
    let b (i : Fin k) := decide ((tests (a i)).species = 1)
    have hb (i : Fin k) : physicalMixedSlotChoice b i = (tests (a i)).species := by
      change (if decide ((tests (a i)).species = 1) = true then (1 : Fin 2) else 0) = (tests (a i)).species
      generalize (tests (a i)).species = u
      fin_cases u <;> decide
    have h := tendsto_physical_terminal_higher_mixedModeComponentCumulant hm hδ hα hα₁ hA hc hstrength hBclamp hk₀
      (by simpa only [Fintype.card_fin] using hk) e b (fun i ↦ (tests (a i)).isImag)
      (fun i ↦ (tests (a i)).leftMode) (fun i ↦ (tests (a i)).rightMode)
      φ W n q counterterm hReach hGap hTail
    simpa only [Y,g,physicalFourierComponentValue,V,Function.comp_apply,hb] using h
  have hSum : Tendsto (fun ε ↦ ∑ a : Fin k → J, C a * Y a ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finset_sum (Finset.univ : Finset (Fin k → J))
      (fun a _ ↦ (hY a).const_mul (C a))
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hSum' := Complex.continuous_re.continuousAt.tendsto.comp hSum
  simp only [Complex.zero_re] at hSum'
  refine hSum'.congr' ?_
  filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin] with ε hGap' hπ' hSmall' hε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let ht := mul_pos hα (sq_pos_of_pos hr)
  have hLp (i : Fin 2) : MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
      physicalHeatSmoothedKernel ht (V ε i z.2) z.1) k (((volume : Measure UnitTorus).prod volume).prod (μ ε)) := by
    let b (_ : Fin k) := decide (i = 1)
    have hb : physicalMixedSlotChoice b ⟨0,by omega⟩ = i := by
      unfold physicalMixedSlotChoice b
      fin_cases i <;> decide
    obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) b
      (by simpa only [Fintype.card_fin] using (show 0<k by omega)) hGap'
    have hLp' := hLp ⟨0,by omega⟩
    simpa only [Fintype.card_fin,Function.comp_apply,hb,ht,V] using hLp'
  letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
  have hV : ∀ᵐ p ∂μ ε, ∀ i f,
      unitTorusL2Conjugation (V ε i p f) = V ε i p (unitTorusL2Conjugation f) :=
    hGap'.mono fun p hp i f ↦ physicalMixedVZOperators_conjugation_commutes φ W hm hδ hr hBclamp
      strength ε (counterterm ε) (q ε) p i f hp
  have h := congrArg Complex.re (realTestedCumulant_physicalFiniteModeObservation_eq (g := g ε) ht (V ε)
    tests w k hV hLp)
  simpa only [Complex.ofReal_re,Function.comp_apply,C,Y] using h.symm

end FixedMass
