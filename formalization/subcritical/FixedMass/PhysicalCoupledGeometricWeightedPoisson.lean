import FixedMass.PhysicalCoupledGeometricPrefixTail
import FixedMass.PhysicalCoupledWeightedPoissonEarlyStage
import FixedMass.PhysicalCoupledWeightedPoissonTelescope
import FixedMass.PhysicalCoupledCountedPrefixGap
import FixedMass.PhysicalTerminalClipping

/-! The geometric Poisson comparison for the literal screened phase.
Only the manuscript's pre-stage large-deviation estimates enter here. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledGeometricWeightedPoisson_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem exists_geometric_physicalWeightedSchedulePhase_poisson_comparison_width_ge_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ strength a ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t) :
    ∃ Bscreen₀ > 0, ∃ Bclip > 0,
      ∀ {J : Type*} (ℓ : RealTorusL2) {Mℓ : ℝ}, 0 ≤ Mℓ →
      (∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ) →
      ∀ {Bscreen D c F : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c), Bscreen₀ ≤ Bscreen → Bclip ≤ D → D*c^2 ≤ 1/8 → 0 ≤ F →
      ∃ rMax > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm r : ℝ), c*ε ≤ r → r ≤ rMax → |counterterm| * (c*ε)^2 ≤ 1/8 →
      ∀ (s : Finset J) (f : J → UnitTorusL2),
      let L := logCutoff ε
      let g := coupling strength ε
      let q := geometricScreeningSteps (mul_pos hc hε) ha (rFinal := r) Bscreen δ
      let U := clampedScreeningInitial hD₀ strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)
      let β (p : Ω) := Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I)
      (∀ i ∈ s, unitTorusL2Conjugation (f i) = f i) → (∑ i ∈ s, ‖f i‖^2) ≤ F →
      (∀ i, physicalScreeningProductLaw P L (physicalStagePrefix q i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (physicalStagePrefix q i ∘ Fin.castSucc))
          p 0 < 5*(q i).delta} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q i).radius))*L))) →
      ‖physicalWeightedSchedulePhase P m hm U q (g^2) g s f L β-
        (∫ p, β p * physicalScreeningPhaseReadout m hm (g^2) g s f (U.operator p) ∂P)‖ ≤
      ((2/Real.log a)*L)*((C*c⁻¹^2)*L^15*Real.exp (-γ*L)+3*Real.exp (-L)) := by
  obtain ⟨Bscreen₀,hBS₀,hGap⟩ := exists_geometricCountedCoupled_prefix_gap_width_ge hm hδ hδSmall
  obtain ⟨Bclip,hBC,hClip⟩ := φ.exists_real_truncation_error W hStrength (show (0 : ℝ) < 12 by norm_num)
  refine ⟨Bscreen₀,hBS₀,Bclip,hBC,?_⟩
  intro J ℓ Mℓ hMℓ hℓ Bscreen D c F hD₀ hc hBSWidth hD hDsmall hF
  have hBS : 0 < Bscreen := hBS₀.trans_le hBSWidth
  let Rch := (5/2)*Bscreen*(a/(a-1))
  have hRch : 0 ≤ Rch := by
    have hDen : 0 < a-1 := sub_pos.mpr ha
    have ha₀ : 0 < a := zero_lt_one.trans ha
    unfold Rch
    positivity
  obtain ⟨K,cut,ball,outer,count,entry,hK,hCut,hBall,hOuter,hCount,hEntry,hLocal⟩ :=
    φ.exists_physicalLocalInsertionGeometry hBS.le hRch hc
  let rMax := min (min 1 (2*Real.pi)⁻¹) (min Bscreen⁻¹ (2*ball)⁻¹)
  have hrMax : 0 < rMax := lt_min (lt_min zero_lt_one (by positivity)) (lt_min (by positivity) (by positivity))
  obtain ⟨N₀,T₀,hN₀,hT₀,hTail⟩ := eventually_geometricPrefixRareCandidateCount_le φ W m hm
    hD₀ hBS hc ha hγ hCount (δ := δ) hBudget
  have hT : 0 ≤ 2/Real.log a := div_nonneg (by norm_num) (Real.log_pos ha).le
  obtain ⟨C,hC,hEarly⟩ := eventually_physicalWeightedSchedulePhase_early_step_le (J := J) φ W hD₀ hStrength hm hδ hc
    hBS (le_refl (12 : ℝ)) (cut := cut) (count := count) (entry := entry) hK hBall hOuter.le hN₀ hT₀ hT hF ℓ hMℓ hℓ
  refine ⟨rMax,hrMax,C,hC,?_⟩
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  filter_upwards [hεOne,hTail,hEarly,hClip,tendsto_logCutoff_atTop.eventually_ge_atTop |Real.log c|]
    with ε hε₁ hTailε hEarlyε hClipε hLog
  intro hε counterterm r hr₀ hr hCounter s f L g q U β hf hFn hRare
  let r₀ := c*ε
  have h₀ : 0 < r₀ := mul_pos hc hε
  have hr₁ : r ≤ 1 := (hr.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hrπ : 2*Real.pi*r ≤ 1 := by
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp
    rw [one_div]
    exact (hr.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hWidth : Bscreen*r ≤ 1 := by
    rw [mul_comm]
    apply (le_div_iff₀ hBS).mp
    rw [one_div]
    exact (hr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hSmallGeom : 2*ball*r ≤ 1 := by
    rw [mul_comm]
    apply (le_div_iff₀ (by positivity : 0 < 2*ball)).mp
    rw [one_div]
    exact (hr.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hWidth₈ : Bscreen*r ≤ 8 := hWidth.trans (by norm_num)
  let I (i : Fin (screeningCount r₀ a r)) := ldBudget strength ν (scaleFraction ε c (q i).radius)
  have hN := geometricScreeningCount_log_bound hε hc ha hr₀ hr₁ hLog
  have hBud (i : Fin (screeningCount r₀ a r)) : 2*(1-scaleFraction ε c (q i).radius)+γ ≤ I i :=
    hBudget _ (scaleFraction_mem hε hε₁ hc (geometricScreeningSteps_radius_lower h₀ ha i))
  have hStep (i : Fin (screeningCount r₀ a r)) :
      ‖physicalWeightedSchedulePhase P m hm U (physicalStagePrefix q i) (g^2) g s f L β-
        physicalWeightedSchedulePhase P m hm U (physicalStagePrefix q i ∘ Fin.castSucc) (g^2) g s f L β‖ ≤
          C*L^15*(q i).radius⁻¹^2*Real.exp (-(I i)*L)+3*Real.exp (-L) := by
    let b := (q i).radius
    let q' := physicalStagePrefix q i
    have hLast : q' (Fin.last i.val) = q i := congrArg q (Fin.ext rfl)
    have hb : b ≤ r := geometricScreeningSteps_radius_upper h₀ ha hr₀ i
    have hLen : ((i.val+1 : ℕ) : ℝ) ≤ (2/Real.log a)*L := (Nat.cast_le.mpr i.isLt).trans hN
    have hScale (j : Fin (i.val+1)) : c*ε ≤ (q' j).radius ∧ (q' j).radius ≤ b ∧ (q' j).delta = δ :=
      ⟨geometricScreeningSteps_radius_lower h₀ ha (Fin.castLE i.isLt j),
        geometricScreeningSteps_radius_prefix_le h₀ ha i j,rfl⟩
    have hG (x : UnitTorus) : Nonempty (PhysicalLocalInsertionGeometry q' φ ε x K cut ball outer count entry) := by
      apply hLocal hε q' x
      · rw [hLast]
        exact geometricScreeningSteps_radius_lower h₀ ha i
      · rw [hLast]
        exact (by gcongr : 2*(ball*b) ≤ 2*(ball*r)).trans (by linarith only [hSmallGeom])
      · intro j
        change Bscreen*(q' j).radius ≤ Bscreen*(q' (Fin.last i.val)).radius
        rw [hLast]
        exact mul_le_mul_of_nonneg_left (hScale j).2.1 hBS.le
      · rfl
      · rw [hLast]
        exact geometricScreeningSteps_prefixInputReach_le h₀ ha hBS.le δ i
    have hBound := hEarlyε hε counterterm q' s f (pr := Real.exp (-(I i)*L))
    have hTail' := hTailε hε counterterm r hr₀ hr₁ hWidth₈ hRare i
    have hRare' := ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg (-(I i)*L)) (hRare i)
    exact hBound (fun j ↦ ⟨(hScale j).1,(hScale j).2.1.trans_eq (congrArg ScreeningRadius.radius hLast).symm,(hScale j).2.2⟩)
      ((congrArg ScreeningRadius.radius hLast).trans_le (hb.trans hr₁)) rfl
      ((mul_le_mul_of_nonneg_left ((congrArg ScreeningRadius.radius hLast).trans_le hb) hBS.le).trans hWidth₈)
      hLen hG hf hFn
      (fun z k₀ k₁ loc₀ loc₁ proj hProj η ↦
        hGap (strength := strength) hBSWidth hD₀ hε hc ha hr₀ hDsmall hCounter haδ hr₁ hrπ hWidth i rfl k₀ k₁ loc₀ loc₁
          z _ _ proj hProj η (φ.coordinateProfile hε (localCubeGaussianDirection
            (q' (Fin.last i.val)).radius (closedBall z (ball*(q' (Fin.last i.val)).radius)) measurableSet_closedBall)))
      (Real.exp_nonneg _) hRare' (fun x ↦ by simpa only [hLast] using hTail' x) (hClipε D hD)
  have hβ : Measurable β := (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)).measurable.comp (W.measurable_evaluate ℓ)
  have hCompare := norm_physicalWeightedSchedulePhase_sub_initial_le_poisson_budget P m hm U q (g^2) g s f
    β hβ (p := (15 : ℕ)) (E := 3) hε hε₁ hc hC (by norm_num) hN I hBud (fun i ↦ by
      rw [← physicalStagePrefix_castSucc_eq q i,Real.rpow_natCast]
      exact hStep i)
  simpa only [Real.rpow_natCast] using hCompare


set_option maxHeartbeats 3700000 in
theorem exists_geometric_physicalWeightedSchedulePhase_poisson_comparison_width_ge
    {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ strength a ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
    (ℓ : RealTorusL2) {Mℓ : ℝ} (hMℓ : 0 ≤ Mℓ)
    (hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |ℓ x| ≤ Mℓ) :
    ∃ Bscreen₀ > 0, ∃ Bclip > 0,
      ∀ {Bscreen D c F : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c), Bscreen₀ ≤ Bscreen → Bclip ≤ D → D*c^2 ≤ 1/8 → 0 ≤ F →
      ∃ rMax > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε : ℝ in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm r : ℝ), c*ε ≤ r → r ≤ rMax → |counterterm| * (c*ε)^2 ≤ 1/8 →
      ∀ (s : Finset J) (f : J → UnitTorusL2),
      let L := logCutoff ε
      let g := coupling strength ε
      let q := geometricScreeningSteps (mul_pos hc hε) ha (rFinal := r) Bscreen δ
      let U := clampedScreeningInitial hD₀ strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)
      let β (p : Ω) := Complex.exp ((W.evaluate ℓ p : ℂ)*Complex.I)
      (∀ i ∈ s, unitTorusL2Conjugation (f i) = f i) → (∑ i ∈ s, ‖f i‖^2) ≤ F →
      (∀ i, physicalScreeningProductLaw P L (physicalStagePrefix q i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q i) (physicalScreeningOnProduct m hm U (physicalStagePrefix q i ∘ Fin.castSucc))
          p 0 < 5*(q i).delta} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q i).radius))*L))) →
      ‖physicalWeightedSchedulePhase P m hm U q (g^2) g s f L β-
        (∫ p, β p * physicalScreeningPhaseReadout m hm (g^2) g s f (U.operator p) ∂P)‖ ≤
      ((2/Real.log a)*L)*((C*c⁻¹^2)*L^15*Real.exp (-γ*L)+3*Real.exp (-L)) := by
  obtain ⟨Bscreen₀,hBS,Bclip,hBC,h⟩ := exists_geometric_physicalWeightedSchedulePhase_poisson_comparison_width_ge_uniform
    φ W hm hδ hδSmall hStrength ha haδ hγ hBudget
  exact ⟨Bscreen₀,hBS,Bclip,hBC,h (J := J) ℓ hMℓ hℓ⟩

end
end FixedMass
