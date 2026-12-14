import FixedMass.PhysicalCandidateOnlyMecke
import FixedMass.ScaleBudget

/-! A direct late-stage estimate for the actual Poisson active-union phase. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalCandidateLatePhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def rareMarkedCentre {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) :
    Set (Ω × (UnitTorus × ℝ)) :=
  {z | screeningEnergy m hm q U z.1 z.2.1 < 5*q.delta}

private theorem measurableSet_rareMarkedCentre {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) :
    MeasurableSet (rareMarkedCentre m hm q U) := by
  let e (z : Ω × (UnitTorus × ℝ)) : Ω × UnitTorus := (z.1,z.2.1)
  have he : Measurable e := measurable_fst.prodMk measurable_snd.fst
  let F (z : Ω × UnitTorus) := screeningEnergy m hm q U z.1 z.2
  have hF : Measurable F := measurable_screeningEnergy m hm q U
  change MeasurableSet {z : Ω × (UnitTorus × ℝ) | (F ∘ e) z < 5*q.delta}
  exact measurableSet_lt (hF.comp he) measurable_const

private theorem measure_rareMarkedCentre_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (a : ℝ≥0∞)
    (hRare : ∀ x : UnitTorus, P {ω | screeningEnergy m hm q U ω x < 5*q.delta} ≤ a) :
    P.prod unitTorusMarkedCentreLaw (rareMarkedCentre m hm q U) ≤ a := by
  rw [Measure.prod_apply_symm (measurableSet_rareMarkedCentre m hm q U)]
  exact (lintegral_mono fun y : UnitTorus × ℝ ↦ hRare y.1).trans_eq (by simp)

private def nonpositiveMarkedCentre {Ω : Type*} : Set (Ω × (UnitTorus × ℝ)) :=
  univ ×ˢ (univ ×ˢ Iic (0 : ℝ))

private theorem measurableSet_nonpositiveMarkedCentre {Ω : Type*} [MeasurableSpace Ω] :
    MeasurableSet (nonpositiveMarkedCentre (Ω := Ω)) :=
  MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Iic)

private theorem measure_nonpositiveMarkedCentre {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) :
    P.prod unitTorusMarkedCentreLaw nonpositiveMarkedCentre = 0 := by
  have h : ActivationDecisionTree.uniformMark (Iic (0 : ℝ)) = 0 := by
    rw [ActivationDecisionTree.uniformMark,Measure.restrict_apply' measurableSet_Icc]
    have hSub : Iic (0 : ℝ) ∩ Icc 0 1 ⊆ {(0 : ℝ)} := by
      intro x hx
      exact mem_singleton_iff.mpr (le_antisymm hx.1 hx.2.1)
    exact measure_mono_null hSub (measure_singleton _)
  rw [nonpositiveMarkedCentre,Measure.prod_prod,unitTorusMarkedCentreLaw,
    Measure.prod_prod,h,mul_zero,mul_zero]

private def noStageCandidate : UnitTorusCandidate := candidateMk 0 Fin.elim0

private theorem physicalCandidateOnlyPhase_noStageCandidate {Ω J : Type*}
    [MeasurableSpace Ω] (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (p : Ω) :
    physicalCandidateOnlyPhase m hm q U σ g s f (p,noStageCandidate) =
      physicalScreeningPhaseReadout m hm σ g s f (U.operator p) := by
  classical
  have hReg : physicalActiveCandidateRegion m hm q U (p,noStageCandidate) = ∅ := by
    ext x
    exact ⟨fun ⟨i,_⟩ ↦ Fin.elim0 i, fun hx ↦ hx.elim⟩
  let A := physicalCandidateOnlyIncrement m hm q U
  have hOp : A.operator (p,noStageCandidate) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [A.operator_coe (p,noStageCandidate) u,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure UnitTorus))] with x hx hZero
    rw [ContinuousLinearMap.zero_apply]
    change A.operator (p,noStageCandidate) u x = (0 : UnitTorusL2) x
    rw [hx,hZero]
    change ((if x ∈ physicalActiveCandidateRegion m hm q U (p,noStageCandidate)
      then 2*q.radius⁻¹^2 else 0 : ℝ) : ℂ)*u x = 0
    rw [hReg,if_neg (not_mem_empty x),Complex.ofReal_zero,zero_mul]
  unfold physicalCandidateOnlyPhase
  rw [physicalCandidateOnlyScreening_operator,show
    (physicalCandidateOnlyIncrement m hm q U).operator (p,noStageCandidate) = 0 from hOp,sub_zero]

theorem physicalCandidateOnlyPhase_empty {Ω J : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (σ g : ℝ) (s : Finset J) (f : J → UnitTorusL2) (p : Ω) :
    physicalCandidateOnlyPhase m hm q U σ g s f (p,candidateMk 0 Fin.elim0) =
      physicalScreeningPhaseReadout m hm σ g s f (U.operator p) :=
  physicalCandidateOnlyPhase_noStageCandidate m hm q U σ g s f p

set_option maxHeartbeats 650000 in
theorem norm_physicalCandidateOnlyPhase_integral_sub_prefix_le_of_rare
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (rate : ℝ≥0) (hδ : 0 < q.delta) {a : ℝ} (ha : 0 ≤ a)
    (hRare : ∀ x : UnitTorus, P {ω | screeningEnergy m hm q U ω x < 5*q.delta} ≤
      ENNReal.ofReal a) :
    let ν := poissonCandidates unitTorusMarkedCentreLaw rate
    let H := physicalCandidateOnlyPhase m hm q U σ g s f
    ‖(∫ p, H p ∂P.prod ν) -
      (∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤ 2*((rate : ℝ)*a) := by
  intro ν H
  let S : Set (Ω × (UnitTorus × ℝ)) := rareMarkedCentre m hm q U ∪ nonpositiveMarkedCentre
  let T : Set (Ω × UnitTorusCandidate) := jointCandidateHits S
  let F (p : Ω) := H (p,noStageCandidate)
  let A := physicalCandidateOnlyScreening m hm q U
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hM : Measurable H := measurable_physicalCandidateOnlyPhase m hm q U σ g s f
  have hFM : Measurable F := hM.comp (measurable_id.prodMk measurable_const)
  have hB (p : Ω × UnitTorusCandidate) : ‖H p‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f (A.operator p) (A.operator_inner_symmetric p)
  have hHB : Integrable H (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    hM.aestronglyMeasurable (ae_of_all _ hB)
  have hFB : Integrable (F ∘ Prod.fst) (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    (hFM.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p ↦ hB (p.1,noStageCandidate))
  have hSm : MeasurableSet S := (measurableSet_rareMarkedCentre m hm q U).union
    measurableSet_nonpositiveMarkedCentre
  have hTm : MeasurableSet T := measurableSet_jointCandidateHits ((0 : UnitTorus),0) hSm
  have hNo (p : Ω × UnitTorusCandidate) (hp : p ∉ T) :
      physicalActiveCandidateRegion m hm q U p = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨i,hi,_⟩ := hx
    apply hp
    refine ⟨i,?_⟩
    by_cases h : screeningEnergy m hm q U p.1 (p.2.2 i).1 < 5*q.delta
    · exact Or.inl h
    · rw [activationProbability_eq_zero hδ (le_of_not_gt h)] at hi
      exact Or.inr ⟨mem_univ _,mem_univ _,hi⟩
  have hPoint (p : Ω × UnitTorusCandidate) : ‖H p-F p.1‖ ≤ T.indicator (fun _ ↦ (2 : ℝ)) p := by
    by_cases hp : p ∈ T
    · rw [indicator_of_mem hp]
      exact (norm_sub_le _ _).trans ((add_le_add (hB p) (hB (p.1,noStageCandidate))).trans_eq (by norm_num))
    · have hEmpty : physicalActiveCandidateRegion m hm q U (p.1,noStageCandidate) = ∅ := by
        ext x
        exact ⟨fun ⟨i,_⟩ ↦ Fin.elim0 i, fun hx ↦ hx.elim⟩
      have hEq : H p = F p.1 := physicalCandidateOnlyPhase_eq_of_region_eq m hm q U σ g s f
        p.1 p.2 noStageCandidate ((hNo p hp).trans hEmpty.symm)
      rw [hEq,sub_self,norm_zero,indicator_of_not_mem hp]
  have hT : (P.prod ν).real T ≤ (rate : ℝ)*a := by
    have hS : P.prod unitTorusMarkedCentreLaw S ≤ ENNReal.ofReal a := by
      calc
        _ ≤ P.prod unitTorusMarkedCentreLaw (rareMarkedCentre m hm q U) +
            P.prod unitTorusMarkedCentreLaw (nonpositiveMarkedCentre (Ω := Ω)) := measure_union_le _ _
        _ ≤ _ := by
          rw [measure_nonpositiveMarkedCentre P,add_zero]
          exact measure_rareMarkedCentre_le P m hm q U _ hRare
    have hPoisson := poissonCandidates_joint_hits_le ((0 : UnitTorus),0) P unitTorusMarkedCentreLaw rate hSm
    have h := hPoisson.trans (mul_le_mul_left' hS (rate : ℝ≥0∞))
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul rate.coe_nonneg] at h
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg rate.coe_nonneg ha) h
  have hFP : (∫ p, F p ∂P) = ∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P :=
    integral_congr_ae (ae_of_all _ (physicalCandidateOnlyPhase_noStageCandidate m hm q U σ g s f))
  have hProd : (∫ p, (F ∘ Prod.fst) p ∂P.prod ν) = ∫ p, F p ∂P := by
    rw [integral_prod _ hFB]
    simp only [Function.comp_apply,integral_const,Measure.real,measure_univ,
      ENNReal.toReal_one,one_smul]
  rw [← hFP,← hProd,← integral_sub hHB hFB]
  calc
    _ ≤ ∫ p, T.indicator (fun _ ↦ (2 : ℝ)) p ∂P.prod ν :=
      norm_integral_le_of_norm_le ((integrable_const _).indicator hTm) (ae_of_all _ hPoint)
    _ = (P.prod ν).real T * 2 := by rw [integral_indicator_const _ hTm,smul_eq_mul]
    _ ≤ _ := by linarith only [hT]

theorem norm_physicalCandidateOnlyPhase_full_le_of_late_budget
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    {ε c I γ : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hc : 0 < c)
    (hδ : 0 < q.delta)
    (hRare : ∀ x : UnitTorus, P {ω | screeningEnergy m hm q U ω x < 5*q.delta} ≤
      ENNReal.ofReal (Real.exp (-I*logCutoff ε)))
    (hBudget : 4*(1-scaleFraction ε c q.radius)+γ ≤ I) :
    let ν := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate (logCutoff ε))
    let H := physicalCandidateOnlyPhase m hm q U σ g s f
    ‖(∫ p, H p ∂P.prod ν) -
      (∫ p, physicalScreeningPhaseReadout m hm σ g s f (U.operator p) ∂P)‖ ≤
      2*(logCutoff ε)^2*c⁻¹^4*Real.exp (-γ*logCutoff ε) := by
  intro ν H
  have h := norm_physicalCandidateOnlyPhase_integral_sub_prefix_le_of_rare P m hm q U hσ hg s f
    (q.poissonRate (logCutoff ε)) hδ (Real.exp_pos _).le hRare
  have hCost := scale_exponential_cost (k := 4) hε hε₁ hc q.radius_pos
    (by simpa only [Nat.cast_ofNat] using hBudget)
  have hRate : (q.poissonRate (logCutoff ε) : ℝ) = (logCutoff ε)^2*q.radius⁻¹^4 := rfl
  rw [hRate] at h
  apply h.trans
  calc
    2*(((logCutoff ε)^2*q.radius⁻¹^4)*Real.exp (-I*logCutoff ε)) =
        (2*(logCutoff ε)^2)*(q.radius⁻¹^4*Real.exp (-I*logCutoff ε)) := by ring
    _ ≤ (2*(logCutoff ε)^2)*(c⁻¹^4*Real.exp (-γ*logCutoff ε)) :=
      mul_le_mul_of_nonneg_left hCost (by positivity)
    _ = _ := by ring

end FixedMass
