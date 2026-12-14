import FixedMass.PhysicalTerminalMixedComponentsRate
import FixedMass.PhysicalTerminalLowModeExpansion

/-! Higher cumulants are uniformly small over the moving physical
low-mode window. A fixed mode limit alone does not give this bound. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingModeCumulants_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem squareSum_periodicFrequency_modeComponentSign (k : Grid 4) (s : Fin 2) :
    squareSum (periodicFrequency 1 (modeComponentSign k s)) = squareSum (periodicFrequency 1 k) := by
  fin_cases s <;> simp [modeComponentSign,squareSum,periodicFrequency,gridPoint,Pi.neg_apply,mul_neg,neg_sq]

theorem norm_modeComponentCoeff_le_one (b : Bool) (s : Fin 2) : ‖modeComponentCoeff b s‖ ≤ 1 := by
  cases b <;> fin_cases s <;> norm_num [modeComponentCoeff,norm_div,Complex.norm_I]

theorem norm_inverse_product_low_heatSymbols_le
    {I : Type*} [Fintype I] {α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ)
    (k l : I → Grid 4) (hk : ∀ i, k i ∈ terminalLowModes hτ) (hl : ∀ i, l i ∈ terminalLowModes hτ) :
    ‖(∏ i, conj (torusHeatSymbol 1 (α*τ) (k i)) * torusHeatSymbol 1 (α*τ) (l i))⁻¹‖ ≤
      Real.exp (2*α*Fintype.card I) := by
  have hOne (i : I) (u : I → Grid 4) (hu : ∀ i, u i ∈ terminalLowModes hτ) :
      ‖torusHeatSymbol 1 (α*τ) (u i)‖⁻¹ ≤ Real.exp α := by
    rw [torusHeatSymbol,Complex.norm_exp,← Real.exp_neg]
    simp only [Complex.neg_re,Complex.ofReal_re,neg_neg]
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left ((mem_terminalLowModes hτ _).1 (hu i)) hα
      simpa only [mul_assoc,mul_one] using h)
  have hMul (i : I) : ‖conj (torusHeatSymbol 1 (α*τ) (k i)) * torusHeatSymbol 1 (α*τ) (l i)‖⁻¹ ≤
      Real.exp α*Real.exp α := by
    rw [norm_mul,Complex.norm_conj,mul_inv]
    exact mul_le_mul (hOne i k hk) (hOne i l hl) (inv_nonneg.mpr (norm_nonneg _)) (Real.exp_nonneg _)
  rw [norm_inv,norm_prod,← Finset.prod_inv_distrib]
  calc
    _ ≤ ∏ _i : I, Real.exp α*Real.exp α :=
      Finset.prod_le_prod (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) fun i _ ↦ hMul i
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,← Real.exp_add,← Real.exp_nat_mul]
      congr 1
      ring

set_option maxHeartbeats 2600000 in
theorem eventually_uniform_higher_physical_terminal_lowComponents
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength Bclamp : ℝ} {ell k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (hCard : 3 ≤ Fintype.card I) (e : I × Bool ≃ Fin (ell+1))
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
        ENNReal.ofReal (Real.exp (-(c*L*z^2)))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in cutoffFilter,
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      ∀ (isNoise isImag : I → Bool) (k l : I → Grid 4),
        (∀ i, k i ∈ terminalLowModes (pow_pos hr 2)) → (∀ i, l i ∈ terminalLowModes (pow_pos hr 2)) →
        ‖uvOrderedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
          (fun i p ↦ (modeComponentValue (isImag i) ((coupling strength ε : ℂ)⁻¹ *
            torusOperatorKernelCoeff (V (physicalMixedSlotChoice isNoise i) p) (k i) (l i)) : ℂ))‖ ≤ η := by
  classical
  have hBefore : ∀ isNoise : I → Bool, ∀ᶠ ε in cutoffFilter,
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      ∀ (isImag : I → Bool) (k l : I → Grid 4),
        (∀ i, k i ∈ terminalLowModes (pow_pos hr 2)) → (∀ i, l i ∈ terminalLowModes (pow_pos hr 2)) →
        ‖uvOrderedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
          (fun i p ↦ (modeComponentValue (isImag i) ((coupling strength ε : ℂ)⁻¹ *
            torusOperatorKernelCoeff (V (physicalMixedSlotChoice isNoise i) p) (k i) (l i)) : ℂ))‖ ≤ η := by
    intro isNoise
    let d := Fintype.card I
    let e₀ := d*k₀+4*ell+8
    obtain ⟨C,L₀,hC,hL₀,hBound⟩ := exists_normalized_physicalMixedModeCumulant_polylog_of_rough (P := P)
      hm hδ hα hα₁ hA hc hstrength hk₀ (by omega : 2 ≤ d) e isNoise
    have hπT : Tendsto (fun ε ↦ 2*Real.pi*terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
      simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2*Real.pi)
    have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
    have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    have hgT : Tendsto (fun ε ↦ |coupling strength ε|) cutoffFilter (𝓝 0) := by
      simpa only [abs_zero] using (coupling_tendsto_real_cutoff_zero strength).abs
    have hg := hgT.eventually_le_const (show (0 : ℝ) < 1 by norm_num)
    have hR : Tendsto (fun L ↦ (finalRadius L)^(2*d-4)*(1+Real.log L)^e₀) atTop (𝓝 0) :=
      tendsto_terminalRadius_log_weight _ _ (by omega)
    have hRate₀ := (hR.comp tendsto_logCutoff_atTop).const_mul (((2 : ℝ)^d)*Real.exp (2*α*d)*C)
    have hRate := hRate₀.eventually_le_const (by rw [mul_zero]; exact hη)
    filter_upwards [hGap,hTail,hReach,hπ,hSmall,hg,hRate,tendsto_logCutoff_atTop.eventually_ge_atTop L₀,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ)),terminalLogScale_eventually_eq] with ε hGap' hTail' hReach' hπ' hSmall' hg' hRate' hL hε hLog
    intro r hr V isImag k l hk hl
    have hε₀ : 0 < ε := hε
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let U (i : I) := V (physicalMixedSlotChoice isNoise i)
    letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P _ _
    obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hBclamp hε₀
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε)
      isNoise (by omega : 0 < d) hGap'
    have hU : ∀ᵐ p ∂μ, ∀ i f, unitTorusL2Conjugation (U i p f) = U i p (unitTorusL2Conjugation f) :=
      hGap'.mono fun p hp i f ↦ physicalMixedVZOperators_conjugation_commutes φ W hm hδ hr hBclamp
        strength ε (counterterm ε) (q ε) p (physicalMixedSlotChoice isNoise i) f hp
    change ‖uvOrderedCumulant μ (fun i p ↦ (modeComponentValue (isImag i)
      ((coupling strength ε : ℂ)⁻¹ * torusOperatorKernelCoeff (U i p) (k i) (l i)) : ℂ))‖ ≤ η
    rw [uvOrderedCumulant_physicalModeComponents_eq (P := μ) ht U k l isImag hU hLp]
    let B := Real.exp (2*α*d)*(C*(1+Real.log (logCutoff ε))^e₀*r^(2*d-4))
    have hB : 0 ≤ B := by
      have hLog₀ := Real.log_nonneg (hL₀.trans hL)
      unfold B
      positivity
    have hEach (a : I → Fin 2) : ‖uvOrderedCumulant μ (fun i p ↦ (coupling strength ε : ℂ)⁻¹ *
        torusOperatorKernelCoeff (U i p) (modeComponentSign (k i) (a i)) (modeComponentSign (l i) (a i)))‖ ≤ B := by
      have hk' (i : I) : modeComponentSign (k i) (a i) ∈ terminalLowModes (pow_pos hr 2) := by
        rw [mem_terminalLowModes,squareSum_periodicFrequency_modeComponentSign]
        exact (mem_terminalLowModes _ _).1 (hk i)
      have hl' (i : I) : modeComponentSign (l i) (a i) ∈ terminalLowModes (pow_pos hr 2) := by
        rw [mem_terminalLowModes,squareSum_periodicFrequency_modeComponentSign]
        exact (mem_terminalLowModes _ _).1 (hl i)
      have h := hBound φ W hBclamp hε₀ hr hL (terminalPhysicalRadius_le_one ε) hπ' hSmall'
        (counterterm ε) (q ε) (by simpa only [abs_zero] using hg') hReach' hGap' hTail'
        (fun i ↦ modeComponentSign (k i) (a i)) (fun i ↦ modeComponentSign (l i) (a i))
      exact h.trans (mul_le_mul_of_nonneg_right (norm_inverse_product_low_heatSymbols_le hα.le (pow_pos hr 2)
        _ _ hk' hl') (mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith [Real.log_nonneg (hL₀.trans hL)]) _)) (pow_nonneg hr.le _)))
    calc
      _ ≤ ∑ _a : I → Fin 2, B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [norm_mul,norm_prod]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun _ _ ↦ norm_nonneg _)
          fun i _ ↦ norm_modeComponentCoeff_le_one (isImag i) (a i))).trans (hEach a)
      _ = (2 : ℝ)^d*B := by simp [d]
      _ ≤ _ := by
        change ((2 : ℝ)^d*Real.exp (2*α*d)*C)*((finalRadius (logCutoff ε))^(2*d-4)*
          (1+Real.log (logCutoff ε))^e₀) ≤ η at hRate'
        have hRad : r = finalRadius (logCutoff ε) := congrArg finalRadius hLog
        refine le_trans ?_ hRate'
        rw [← hRad]
        unfold B
        ring_nf
        exact le_rfl
  exact Filter.eventually_all.2 hBefore

set_option maxHeartbeats 2600000 in
theorem tendsto_physical_terminal_movingLowModeObservation_higherCumulant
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
    (J : ℝ → Type*) [∀ ε, Fintype (J ε)] [∀ ε, Inhabited (J ε)]
    (tests : ∀ ε, J ε → PhysicalFourierComponent) (w : ∀ ε, J ε → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ᶠ ε in cutoffFilter, ∑ j : J ε, |w ε j| ≤ M)
    (hLow : ∀ᶠ ε in cutoffFilter, ∀ j : J ε,
      let hτ := pow_pos (terminalPhysicalRadius_pos ε) 2
      (tests ε j).leftMode ∈ terminalLowModes hτ ∧ (tests ε j).rightMode ∈ terminalLowModes hτ) :
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      realTestedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (physicalFiniteModeObservation V (coupling strength ε) (tests ε) (w ε)) k) cutoffFilter (𝓝 0) := by
  classical
  let e : Fin k × Bool ≃ Fin ((2*k-1)+1) := Fintype.equivOfCardEq (by simp; omega)
  have hπT : Tendsto (fun ε ↦ 2*Real.pi*terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2*Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let B := η/(2*(1+M^k))
  have hB : 0 < B := by unfold B; positivity
  have hBound := eventually_uniform_higher_physical_terminal_lowComponents hm hδ hα hα₁ hA hc hstrength hBclamp hk₀
    (by simpa only [Fintype.card_fin] using hk) e φ W n q counterterm hReach hGap hTail hB
  filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hBound,hw,hLow]
    with ε hGap' hπ' hSmall' hε hBound' hw' hLow'
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
  let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  let g := coupling strength ε
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P _ _
  have hLp (i : Fin 2) : MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin (n ε) → UnitTorusCandidate)) ↦
      physicalHeatSmoothedKernel ht (V i z.2) z.1) k (((volume : Measure UnitTorus).prod volume).prod μ) := by
    let b (_ : Fin k) := decide (i = 1)
    have hb : physicalMixedSlotChoice b ⟨0,by omega⟩ = i := by
      unfold physicalMixedSlotChoice b
      fin_cases i <;> decide
    obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) b
      (by simpa only [Fintype.card_fin] using (show 0<k by omega)) hGap'
    have hLp' := hLp ⟨0,by omega⟩
    simpa only [Fintype.card_fin,Function.comp_apply,hb,ht,V] using hLp'
  have hV : ∀ᵐ p ∂μ, ∀ i f,
      unitTorusL2Conjugation (V i p f) = V i p (unitTorusL2Conjugation f) :=
    hGap'.mono fun p hp i f ↦ physicalMixedVZOperators_conjugation_commutes φ W hm hδ hr hBclamp
      strength ε (counterterm ε) (q ε) p i f hp
  have hEach (a : Fin k → J ε) : ‖uvOrderedCumulant μ
      (fun i p ↦ (physicalFourierComponentValue V g (tests ε (a i)) p : ℂ))‖ ≤ B := by
    let b (i : Fin k) := decide ((tests ε (a i)).species = 1)
    have hb (i : Fin k) : physicalMixedSlotChoice b i = (tests ε (a i)).species := by
      change (if decide ((tests ε (a i)).species = 1) = true then (1 : Fin 2) else 0) = (tests ε (a i)).species
      generalize (tests ε (a i)).species = j
      fin_cases j <;> decide
    simpa only [physicalFourierComponentValue,V,g,μ,hb] using
      hBound' b (fun i ↦ (tests ε (a i)).isImag) (fun i ↦ (tests ε (a i)).leftMode) (fun i ↦ (tests ε (a i)).rightMode)
        (fun i ↦ (hLow' (a i)).1) (fun i ↦ (hLow' (a i)).2)
  change dist (realTestedCumulant μ (physicalFiniteModeObservation V g (tests ε) (w ε)) k) 0 < η
  rw [dist_zero_right,← Complex.norm_real,realTestedCumulant_physicalFiniteModeObservation_eq ht V (tests ε) (w ε) k hV hLp]
  calc
    _ ≤ ∑ a : Fin k → J ε, (∏ i, |w ε (a i)|)*B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [norm_mul,norm_prod]
      simp only [Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hEach a) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    _ = (∑ j : J ε, |w ε j|)^k*B := by
      rw [← Finset.sum_mul]
      congr 1
      calc
        _ = ∏ _i : Fin k, ∑ j : J ε, |w ε j| :=
          (Fintype.prod_sum (κ := fun _ : Fin k ↦ J ε) (fun _ j ↦ |w ε j|)).symm
        _ = _ := by simp
    _ ≤ M^k*B := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hw' _) hB.le
    _ < η := by
      unfold B
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      nlinarith only [hη,mul_nonneg hη.le (pow_nonneg hM k)]

end
end FixedMass
