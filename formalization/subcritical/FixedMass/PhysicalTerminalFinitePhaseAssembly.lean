import FixedMass.PhysicalTerminalCovarianceAssembly

/-! Fixed terminal tests from the two nontrivial covariance masses. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalFinitePhaseAssembly_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Inhabited J]
  {P : Measure Ω} [IsProbabilityMeasure P]

def physicalTerminalFiniteModeVariance (ordinary : ℂ) (mixed : ℝ)
    (tests : J → PhysicalFourierComponent) (w : J → ℝ) : ℝ :=
  (∑ a : Fin 2 → J, ∑ b : Fin 2 → Fin 2,
    physicalFourierSignWeight tests w a b *
      physicalTerminalModeCovarianceLimit ordinary mixed (tests (a 0)).species (tests (a 1)).species
        (fun i ↦ (physicalFourierSignArray tests a b i).1)
        (fun i ↦ (physicalFourierSignArray tests a b i).2)).re

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_finiteMode_characteristic_of_terminal_masses
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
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
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (ordinary : ℂ) (mixed t : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let g (ε : ℝ) := coupling strength ε
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    let Y (ε : ℝ) := physicalFiniteModeObservation (V ε) (g ε) tests w
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2) cutoffFilter (𝓝 ordinary) →
    Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 mixed) →
    Tendsto (fun ε ↦ realTestedCumulant (μ ε) (Y ε) 1) cutoffFilter (𝓝 0) →
    Tendsto (fun ε ↦ testedCharacteristic (μ ε) (Y ε) t) cutoffFilter
      (𝓝 (centeredGaussianChar (physicalTerminalFiniteModeVariance ordinary mixed tests w) t)) := by
  intro μ r hr V g X F Y hOrd hMixed hFirst
  let C (a : Fin 2 → J) (b : Fin 2 → Fin 2) :=
    physicalTerminalModeCovarianceLimit ordinary mixed (tests (a 0)).species (tests (a 1)).species
      (fun i ↦ (physicalFourierSignArray tests a b i).1) (fun i ↦ (physicalFourierSignArray tests a b i).2)
  have hC := tendsto_physical_terminal_FourierCovariance_of_masses hm hδ hα hα₁ hA hc hstrength hBclamp
    hk₀ e φ W n q counterterm hReach hGap hTail ordinary mixed hOrd hMixed
  exact tendsto_physical_terminal_finiteMode_characteristic_of_fourierCovariances hm hδ hα hα₁ hA hc
    hstrength hBclamp hk₀ tests w φ W n q counterterm hReach hGap hTail t C hFirst
    (fun a b ↦ hC (fun i ↦ (tests (a i)).species) (fun i ↦ (physicalFourierSignArray tests a b i).1)
      (fun i ↦ (physicalFourierSignArray tests a b i).2))

end FixedMass
