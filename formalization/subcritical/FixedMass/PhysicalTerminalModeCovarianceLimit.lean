import FixedMass.PhysicalTestedCovarianceDiagonal

/-! Fixed Fourier covariance limits from the physical diagonal mass
and the proved terminal first relative moment. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalModeCovarianceLimit_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_modeCovariance_of_diagonalMass
    {m δ α strength Bclamp : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp)
    (e : Fin 2 × Bool ≃ Fin 4) (isNoise : Fin 2 → Bool) (k l : Fin 2 → Grid 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (C : ℝ) (d : ℕ) (c : ℂ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let ht (ε : ℝ) := mul_pos hα (sq_pos_of_pos (hr ε))
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε) ∘ physicalMixedSlotChoice isNoise
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (ht ε) (V ε) e
    let g (ε : ℝ) := coupling strength ε
    (∀ᶠ ε in cutoffFilter,
      Integrable (fun z ↦ ‖F ε z‖ * ∑ i : Fin 3, ‖z i‖) ∧
      (∫ z, ‖F ε z‖ * ∑ i : Fin 3, ‖z i‖) ≤
        (g ε)^2 * (C * (finalRadius (logCutoff ε) * (1+Real.log (logCutoff ε))^d))) →
    Tendsto (fun ε ↦ (∫ z, F ε z) / (g ε : ℂ)^2) cutoffFilter (𝓝 c) →
    Tendsto (fun ε ↦ uvOrderedCumulant (μ ε)
      (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε i p) (k i) (l i))) cutoffFilter
      (𝓝 (c * ∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x)) := by
  intro μ r hr ht V F g hMoment hMass
  obtain ⟨B,hBound⟩ := exists_norm_physicalModeCovariance_sub_diagonal_le k l e
  let S (ε : ℝ) := ∏ i, conj (torusHeatSymbol 1 (α*(r ε)^2) (k i)) * torusHeatSymbol 1 (α*(r ε)^2) (l i)
  let N (ε : ℝ) := uvOrderedCumulant (μ ε)
    (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε i p) (k i) (l i))
  let A (ε : ℝ) := (∫ z, F ε z) / (g ε : ℂ)^2
  let D := ∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x
  have hB (ε : ℝ) : ∀ {t : ℝ} (ht : 0 < t) (V : Fin 2 → (Ω × (Fin (n ε) → UnitTorusCandidate)) → UnitTorusOperator),
      (∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
        physicalHeatSmoothedKernel ht (V i z.2) z.1)
        2 (((volume : Measure UnitTorus).prod volume).prod (μ ε))) →
      Measurable (physicalHeatCumulant (μ ε) ht V) →
      Integrable (physicalHeatCumulant (μ ε) ht V) →
      (∀ a z, physicalHeatCumulant (μ ε) ht V ((a + ·) ∘ z) = physicalHeatCumulant (μ ε) ht V z) →
      Integrable (fun z : Fin 3 → UnitTorus ↦ ‖physicalRelativeCumulant (μ ε) ht V e z‖ * ∑ i, ‖z i‖) →
      ‖(∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)) *
          uvOrderedCumulant (μ ε) (fun i ω ↦ torusOperatorKernelCoeff (V i ω) (k i) (l i)) -
          (∫ z, physicalRelativeCumulant (μ ε) ht V e z) * D‖ ≤
        (B : ℝ) * ∫ z : Fin 3 → UnitTorus, ‖physicalRelativeCumulant (μ ε) ht V e z‖ * ∑ i, ‖z i‖ := by
    letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
    intro t
    exact hBound (P := μ ε) (t := t)
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hErr : Tendsto (fun ε ↦ S ε * N ε - A ε * D) cutoffFilter (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hRate := (tendsto_terminalRadius_single_log_weight d).const_mul ((B : ℝ)*C)
    simp only [mul_zero] at hRate
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRate
    filter_upwards [hGap,hMoment,hπ,hSmall,self_mem_nhdsWithin,
      coupling_eventually_pos_real_cutoff hstrength] with ε hGap' hMoment' hπ' hSmall' hε hg
    obtain ⟨hLp,hI,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα (hr ε) hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) isNoise
      (by simp : 0 < Fintype.card (Fin 2)) hGap'
    have hV (i : Fin 2) (f : UnitTorusL2) : Measurable (fun p ↦ V ε i p f) :=
      measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp strength ε (counterterm ε)
        (q ε) (physicalMixedSlotChoice isNoise i) f
    have hSta (a : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
        physicalHeatCumulant (μ ε) (ht ε) (V ε) ((a + ·) ∘ z) = physicalHeatCumulant (μ ε) (ht ε) (V ε) z :=
      physicalMixedVZCumulant_translate_slots (ht ε) φ W m ((r ε)^2) hm (pow_pos (hr ε) 2) hBclamp hε
        strength (counterterm ε) (logCutoff ε) (q ε) (physicalMixedSlotChoice isNoise) z a
    have h := hB ε (ht ε) (V ε) (by simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp)
      (measurable_physicalHeatCumulant (μ ε) (ht ε) (V ε) hV) hI hSta hMoment'.1
    let Z := uvOrderedCumulant (μ ε) (fun i p ↦ torusOperatorKernelCoeff (V ε i p) (k i) (l i))
    have hN : N ε = ((g ε : ℂ)^2)⁻¹ * Z := by
      simp only [N, uvOrderedCumulant_mul_slots,Finset.prod_const, Finset.card_univ,Fintype.card_fin,inv_pow,Z]
    have hEq : S ε * N ε - A ε * D =
        ((g ε : ℂ)^2)⁻¹ * (S ε * Z - (∫ z, F ε z) * D) := by
      rw [hN]
      dsimp only [A]
      rw [div_eq_mul_inv]
      ring
    rw [hEq,norm_mul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg hg.le]
    have h₀ : 0 ≤ ((g ε)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hMoment'.2 B.coe_nonneg)) h₀).trans_eq ?_
    let T := finalRadius (logCutoff ε) * (1+Real.log (logCutoff ε))^d
    change (g ε ^ 2)⁻¹ * ((B : ℝ) * (g ε ^ 2 * (C*T))) = ((B : ℝ)*C)*T
    have hg' : g ε^2 ≠ 0 := pow_ne_zero _ hg.ne'
    calc
      _ = ((g ε ^ 2)⁻¹ * g ε ^ 2) * (((B : ℝ)*C)*T) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hg',one_mul]
  have hSN : Tendsto (fun ε ↦ S ε * N ε) cutoffFilter (𝓝 (c*D)) := by
    change Tendsto A cutoffFilter (𝓝 c) at hMass
    have h := hErr.add (hMass.mul_const D)
    change Tendsto (fun ε ↦ (S ε * N ε - A ε * D) + A ε * D) cutoffFilter (𝓝 (0+c*D)) at h
    simpa only [sub_add_cancel,zero_add] using h
  have hSym : Tendsto S cutoffFilter (𝓝 1) := by
    let s (t : ℝ) := ∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)
    have h (u : Grid 4) : Continuous (fun t : ℝ ↦ torusHeatSymbol 1 t u) := by
      unfold torusHeatSymbol
      fun_prop
    have hs : Continuous s := continuous_finset_prod _ fun i _ ↦
      (Complex.continuous_conj.comp (h (k i))).mul (h (l i))
    have hs₀ : s 0 = 1 := by simp [s,torusHeatSymbol]
    have hrT := (tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hrT
    simpa only [hs₀, Function.comp_apply] using hs.continuousAt.tendsto.comp hrT
  have h := (hSym.inv₀ one_ne_zero).mul hSN
  simp only [inv_one,one_mul] at h
  refine h.congr fun ε ↦ ?_
  have hS : S ε ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ torusHeatSymbol_pair_ne_zero _ _ _
  rw [← mul_assoc,inv_mul_cancel₀ hS,one_mul]

end FixedMass
