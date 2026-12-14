import FixedMass.PhysicalTerminalNoiseFourier
import FixedMass.PhysicalTerminalOrdinaryCovariance

/-! The three terminal covariance masses determine every fixed tested entry. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalCovarianceAssembly_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem uvOrderedCumulant_two_swap {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (X Y : Ξ → ℂ) :
    uvOrderedCumulant μ (![Y,X] : Fin 2 → Ξ → ℂ) =
      uvOrderedCumulant μ (![X,Y] : Fin 2 → Ξ → ℂ) := by
  simp only [uvOrderedCumulant_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_comm]

def physicalTerminalModeCovarianceLimit (ordinary : ℂ) (mixed : ℝ)
    (a b : Fin 2) (k l : Fin 2 → Grid 4) : ℂ :=
  (if a = 0 then if b = 0 then ordinary else (mixed : ℂ)
    else if b = 0 then (mixed : ℂ) else 1) *
  (if l 0+l 1 = k 0+k 1 then 1 else 0)

theorem tendsto_physical_terminal_pure_noise_FourierCovariance_product
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hstrength : 0 < strength)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (k l : Fin 2 → Grid 4) :
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos (terminalPhysicalRadius_pos ε) 2)
        hB strength ε (counterterm ε) (q ε)
      uvOrderedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (fun i p ↦ (coupling strength ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V 1 p) (k i) (l i)))
      cutoffFilter (𝓝 (if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0)) := by
  refine (tendsto_physical_terminal_pure_noise_FourierCovariance φ W hstrength k l).congr fun ε ↦ ?_
  let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  let M : C(UnitTorus, ℂ) →L[ℂ] UnitTorusOperator := torusMultiplicationCLM
  let g := coupling strength ε
  let Y (i : Fin 2) (p : Ω) :=
    (g : ℂ)⁻¹ * torusOperatorKernelCoeff (torusMultiplication ((g : ℂ) • φ.sample W ε p)) (k i) (l i)
  have hMP : MeasurePreserving (Prod.fst : Ω × (Fin (n ε) → UnitTorusCandidate) → Ω) μ P := by
    refine ⟨measurable_fst,?_⟩
    dsimp only [μ,physicalScreeningProductLaw]
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hY (i : Fin 2) : Measurable (Y i) := by
    apply measurable_const.mul
    exact measurable_kernelPair
      (fun f ↦ (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.measurable.comp
        (M.continuous.measurable.comp ((measurable_const (a := (g : ℂ))).smul (φ.measurable_sample W ε))))
      (torusOperatorMode 1 (k i)) (torusOperatorMode 1 (l i))
  exact (uvOrderedCumulant_comp_measurePreserving hMP Y hY).symm

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_FourierCovariance_of_masses
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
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
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (ordinary : ℂ) (mixed : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let g (ε : ℝ) := coupling strength ε
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2) cutoffFilter (𝓝 ordinary) →
    Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 mixed) →
    ∀ (s : Fin 2 → Fin 2) (k l : Fin 2 → Grid 4),
      Tendsto (fun ε ↦ uvOrderedCumulant (μ ε)
        (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε (s i) p) (k i) (l i))) cutoffFilter
        (𝓝 (physicalTerminalModeCovarianceLimit ordinary mixed (s 0) (s 1) k l)) := by
  intro μ r hr V g X F hOrd hMass s k l
  have hS : s = ![s 0,s 1] := by
    funext j
    fin_cases j <;> rfl
  have hO := tendsto_physical_terminal_ordinary_modeCovariance_of_varianceFlow hm hδ hα hα₁ hA hc
    hstrength hBclamp hk₀ e k l φ W n q counterterm hReach hGap hTail ordinary hOrd
  have hM (k l : Fin 2 → Grid 4) :=
    tendsto_physical_terminal_mixed_modeCovariance_of_rough_and_real_constantMass hm hδ hα hα₁ hA hc
      hstrength hBclamp hk₀ e k l φ W n q counterterm hReach hGap hTail mixed hMass
  generalize hs₀ : s 0 = a
  generalize hs₁ : s 1 = b
  rw [hs₀,hs₁] at hS
  rw [hS]
  have hConst₀ : (![0,0] : Fin 2 → Fin 2) = fun _ ↦ 0 := by
    funext j
    fin_cases j <;> rfl
  have hConst₁ : (![1,1] : Fin 2 → Fin 2) = fun _ ↦ 1 := by
    funext j
    fin_cases j <;> rfl
  have hId : (![0,1] : Fin 2 → Fin 2) = id := by
    funext j
    fin_cases j <;> rfl
  fin_cases a <;> fin_cases b
  · simpa [hConst₀,physicalTerminalModeCovarianceLimit] using hO
  · simpa [hId,physicalTerminalModeCovarianceLimit, integral_torusCovarianceEndpointTest_diag] using hM k l
  · let k' : Fin 2 → Grid 4 := ![k 1,k 0]
    let l' : Fin 2 → Grid 4 := ![l 1,l 0]
    have h := hM k' l'
    have hL : (∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k' l' i x) =
        if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0 := by
      rw [integral_torusCovarianceEndpointTest_diag]
      simp only [k',l',Matrix.cons_val_zero,Matrix.cons_val_one,add_comm]
    rw [hL] at h
    have h' : Tendsto (fun ε ↦ uvOrderedCumulant (μ ε) (fun i p ↦
        (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε (![1,0] i) p) (k i) (l i))) cutoffFilter
        (𝓝 ((mixed : ℂ) * if l 0+l 1 = k 0+k 1 then 1 else 0)) := by
      refine h.congr fun ε ↦ ?_
      let Y (i : Fin 2) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
        (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε (![1,0] i) p) (k i) (l i)
      have hE : (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε i p) (k' i) (l' i)) =
          (![Y 1,Y 0] : Fin 2 → _ → ℂ) := by
        funext i
        fin_cases i <;> rfl
      change uvOrderedCumulant (μ ε) _ = uvOrderedCumulant (μ ε) Y
      rw [hE,uvOrderedCumulant_two_swap]
      congr 1
      funext i
      fin_cases i <;> rfl
    simpa [physicalTerminalModeCovarianceLimit] using h'
  · simpa [hConst₁,physicalTerminalModeCovarianceLimit] using
      tendsto_physical_terminal_pure_noise_FourierCovariance_product φ W hm hBclamp hstrength n q counterterm k l

end FixedMass
