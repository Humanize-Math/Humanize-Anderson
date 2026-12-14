import FixedMass.PhysicalCoupledGeometricWeightedPoisson
import FixedMass.PhysicalCoupledPoissonUnclipped
import FixedMass.PhysicalCoupledPoissonSupplyLaw
import FixedMass.PhysicalTerminalSupply

/-! The two literal positive-absorption expectations agree along the
terminal geometric schedule. The sole random input here is pre-stage
large deviation for that same schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonTerminalLimit_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3300000 in
theorem exists_geometric_terminalWeightedPoisson_phase_difference_tendsto_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ strength a ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t) :
    ∃ Bscreen₀ > 0, ∃ Bclip > 0,
      ∀ {J : Type*} (ℓ : RealTorusL2) {Mℓ : ℝ}, 0 ≤ Mℓ →
      (∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ) →
      ∀ {Bscreen D c : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c), Bscreen₀ ≤ Bscreen → Bclip ≤ D → D*c^2 ≤ 1/8 →
      ∀ (counterterm : ℝ → ℝ), (∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ 1/8) →
      ∀ (s : Finset J) (f : J → UnitTorusL2), (∀ i ∈ s, unitTorusL2Conjugation (f i) = f i) →
      let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hc ε) ha Bscreen δ
      let U (ε : ℝ) := clampedScreeningInitial hD₀ strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let g (ε : ℝ) := coupling strength ε
      let β (p : Ω) := Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I)
      (∀ᶠ ε in cutoffFilter, ∀ i : Fin (n ε),
        physicalScreeningProductLaw P (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
          {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
            (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
          ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) →
      Tendsto (fun ε ↦ (∫ p, fixedMassResolventPhase m hm strength ε (counterterm ε) ((g ε^2 : ℝ)*Complex.I)
        (g ε) s (fun _ ↦ 1) f (φ.sample W ε p,W.evaluate ℓ p) ∂P) -
        physicalWeightedSchedulePhase P m hm (U ε) (q ε) (g ε^2) (g ε) s f (terminalLogScale ε) β)
        cutoffFilter (𝓝 0) := by
  obtain ⟨Bscreen₀,hBS,Bclip₀,hBC₀,hGeom⟩ :=
    exists_geometric_physicalWeightedSchedulePhase_poisson_comparison_width_ge_uniform φ W hm hδ hδSmall
      hStrength ha haδ hγ hBudget
  obtain ⟨Bclip₁,hBC₁,hClip⟩ := φ.exists_real_truncation_error W hStrength (show (0 : ℝ) < 12 by norm_num)
  let Bclip := max Bclip₀ Bclip₁
  refine ⟨Bscreen₀,hBS,Bclip,hBC₀.trans_le (le_max_left _ _),?_⟩
  intro J ℓ Mℓ hMℓ hℓ Bscreen D c hD₀ hc hScreen hD hDsmall counterterm hC s f hf n q U g β hRare
  let F := ∑ i ∈ s, ‖f i‖^2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨rMax,hrMax,C,hC₀,hGeo⟩ := hGeom (J := J) ℓ hMℓ hℓ hD₀ hc hScreen ((le_max_left _ _).trans hD) hDsmall hF
  have hRate := tendsto_physicalWeightedPoisson_stage_budget_zero (2/Real.log a) C c (15 : ℕ) 3 hγ
  have hClipRate : Tendsto (fun ε : ℝ ↦ 2*Real.exp (-12*logCutoff ε)) cutoffFilter (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 12 (by norm_num)).comp tendsto_logCutoff_atTop
    simpa only [Real.rpow_zero,one_mul,mul_zero,neg_mul] using h.const_mul (2 : ℝ)
  have hrEventually := tendsto_terminalPhysicalRadius_zero.eventually_lt_const hrMax
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [Real.rpow_natCast,zero_add] using hClipRate.add hRate)
  filter_upwards [hGeo,hClip,hRare,hC,hrEventually,eventually_terminalMicroscopicRadius_le c,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ)),terminalLogScale_eventually_eq,
    coupling_eventually_pos_real_cutoff hStrength] with ε hGeoε hClipε hRareε hCε hrε hFine hε hL hg
  change 0 < ε at hε
  have hFine' : c*ε ≤ terminalPhysicalRadius ε := by simpa only [terminalMicroscopicRadius,if_pos hε] using hFine
  have hRadiusEq : terminalMicroscopicRadius c ε = c*ε := if_pos hε
  let rare (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) : Prop :=
    let qρ := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) hρ ha Bscreen δ
    ∀ i, physicalScreeningProductLaw P L (physicalStagePrefix qρ i ∘ Fin.castSucc)
      {p | screeningEnergy m hm (qρ i) (physicalScreeningOnProduct m hm (U ε) (physicalStagePrefix qρ i ∘ Fin.castSucc))
        p 0 < 5*(qρ i).delta} ≤
      ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (qρ i).radius))*L))
  have hRareMove {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h : ρ₁ = ρ₂) (L : ℝ) :
      rare ρ₁ h₁ L = rare ρ₂ h₂ L := by subst ρ₂; rfl
  have hRare' : rare (c*ε) (mul_pos hc hε) (logCutoff ε) := by
    rw [← hRareMove (terminalMicroscopicRadius_pos hc ε) (mul_pos hc hε) hRadiusEq,← hL]
    exact hRareε
  have hPhase := hGeoε hε (counterterm ε) (terminalPhysicalRadius ε) hFine' hrε.le hCε s f hf (le_refl F) hRare'
  have hInitial := norm_fixedMassResolventPhase_expectation_sub_clamped_le φ W hD₀ m hm strength ε (counterterm ε)
    (sq_pos_of_pos hg) hg s f (W.evaluate ℓ) (W.measurable_evaluate ℓ)
  have hClipBound := hClipε D ((le_max_right _ _).trans hD)
  have hInitial' := hInitial.trans (mul_le_mul_of_nonneg_left hClipBound (by norm_num : (0 : ℝ) ≤ 2))
  let O := ∫ p, fixedMassResolventPhase m hm strength ε (counterterm ε) ((g ε^2 : ℝ)*Complex.I)
    (g ε) s (fun _ ↦ 1) f (φ.sample W ε p,W.evaluate ℓ p) ∂P
  let I := ∫ p, β p * physicalScreeningPhaseReadout m hm (g ε^2) (g ε) s f ((U ε).operator p) ∂P
  let T := physicalWeightedSchedulePhase P m hm (U ε) (q ε) (g ε^2) (g ε) s f (terminalLogScale ε) β
  let phase (ρ : ℝ) (hρ : 0 < ρ) (L : ℝ) := physicalWeightedSchedulePhase P m hm (U ε)
    (geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) hρ ha Bscreen δ) (g ε^2) (g ε) s f L β
  have hPhaseMove {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) (h : ρ₁ = ρ₂) (L : ℝ) :
      phase ρ₁ h₁ L = phase ρ₂ h₂ L := by subst ρ₂; rfl
  change ‖O-T‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub O I T).trans (add_le_add hInitial' ?_)
  rw [norm_sub_rev I T]
  change ‖phase (terminalMicroscopicRadius c ε) (terminalMicroscopicRadius_pos hc ε) (terminalLogScale ε)-I‖ ≤ _
  rw [hPhaseMove (terminalMicroscopicRadius_pos hc ε) (mul_pos hc hε) hRadiusEq,hL]
  exact hPhase

set_option maxHeartbeats 3300000 in
theorem exists_geometric_terminalWeightedPoisson_phase_difference_tendsto
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ strength a ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
    (ℓ : RealTorusL2) {Mℓ : ℝ} (hMℓ : 0 ≤ Mℓ)
    (hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ) :
    ∃ Bscreen₀ > 0, ∃ Bclip > 0,
      ∀ {Bscreen D c : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c), Bscreen₀ ≤ Bscreen → Bclip ≤ D → D*c^2 ≤ 1/8 →
      ∀ (counterterm : ℝ → ℝ), (∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ 1/8) →
      ∀ (s : Finset J) (f : J → UnitTorusL2), (∀ i ∈ s, unitTorusL2Conjugation (f i) = f i) →
      let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hc ε) ha Bscreen δ
      let U (ε : ℝ) := clampedScreeningInitial hD₀ strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let g (ε : ℝ) := coupling strength ε
      let β (p : Ω) := Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I)
      (∀ᶠ ε in cutoffFilter, ∀ i : Fin (n ε),
        physicalScreeningProductLaw P (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
          {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
            (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
          ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) →
      Tendsto (fun ε ↦ (∫ p, fixedMassResolventPhase m hm strength ε (counterterm ε) ((g ε^2 : ℝ)*Complex.I)
        (g ε) s (fun _ ↦ 1) f (φ.sample W ε p,W.evaluate ℓ p) ∂P) -
        physicalWeightedSchedulePhase P m hm (U ε) (q ε) (g ε^2) (g ε) s f (terminalLogScale ε) β)
        cutoffFilter (𝓝 0) := by
  obtain ⟨Bscreen₀,hBS,Bclip,hBC,h⟩ := exists_geometric_terminalWeightedPoisson_phase_difference_tendsto_uniform
    φ W hm hδ hδSmall hStrength ha haδ hγ hBudget
  exact ⟨Bscreen₀,hBS,Bclip,hBC,h (J := J) ℓ hMℓ hℓ⟩

end
end FixedMass
