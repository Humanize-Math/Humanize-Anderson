import FixedMass.PhysicalCandidateOnlyMecke
import FixedMass.RareCandidateCoverage

/-! Restoration of the uncovered-set increment at the nominal Poisson
intensity, for the actual nonreal resolvent phase. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance physicalCandidateUncoveredPhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalFullScreeningSection {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) :
    ScreeningPotentialSection (Ω × UnitTorusCandidate) :=
  (U.reindex Prod.fst measurable_fst).advance m hm q Prod.snd measurable_snd

theorem physicalFullScreeningSection_operator_eq_of_covered
    {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (p : Ω × UnitTorusCandidate)
    (h : ∀ x : UnitTorus, ∃ i : Fin p.2.1, dist x (p.2.2 i).1 ≤ q.width/8) :
    (physicalFullScreeningSection m hm q U).operator p =
      (physicalCandidateOnlyScreening m hm q U).operator p := by
  let A := physicalFullScreeningSection m hm q U
  let B := physicalCandidateOnlyScreening m hm q U
  have hVal (x : UnitTorus) : A.value (p,x) = B.value (p,x) := by
    have hEnergy : screeningEnergy m hm q (U.reindex Prod.fst measurable_fst) p =
        screeningEnergy m hm q U p.1 := by
      funext y
      exact screeningEnergy_eq_of_agree m hm q _ _ _ _ y (fun _ _ ↦ rfl)
    have hRegion :
        x ∈ screeningRegion q.width q.delta (fun j ↦ (p.2.2 j).1) (fun j ↦ (p.2.2 j).2)
            (screeningEnergy m hm q U p.1) ↔
          x ∈ physicalActiveCandidateRegion m hm q U p := by
      constructor
      · intro hx
        rcases hx with hx | hx
        · exact hx
        · obtain ⟨i,hi⟩ := h x
          exact (not_lt_of_ge hi (hx i)).elim
      · exact Or.inl
    dsimp only [A,B,physicalFullScreeningSection,ScreeningPotentialSection.advance,
      physicalScreeningIncrement,physicalCandidateOnlyScreening,
      physicalCandidateOnlyIncrement]
    unfold addScreeningPotential
    rw [hEnergy]
    by_cases hx : x ∈ physicalActiveCandidateRegion m hm q U p
    · rw [if_pos hx,if_pos (hRegion.mpr hx)]
      rfl
    · rw [if_neg hx,if_neg (hRegion.not.mpr hx)]
      rfl
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [A.operator_coe p u,B.operator_coe p u] with x hx hy
  rw [hx,hy,hVal]

def physicalFullScreeningPhase {Ω J : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (p : Ω × UnitTorusCandidate) : ℂ :=
  physicalScreeningPhaseReadout m hm σ g s f ((physicalFullScreeningSection m hm q U).operator p)

theorem measurable_physicalFullScreeningPhase {Ω J : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) :
    Measurable (physicalFullScreeningPhase m hm q U σ g s f) := by
  let A := physicalFullScreeningSection m hm q U
  have hR := measurable_terminalShiftedInverse_of_apply m hm σ A.operator A.bound_nonneg
    A.operator_norm_le A.operator_measurable
  change Measurable (fun p ↦ physicalScreeningPhaseReadout m hm σ g s f (A.operator p))
  unfold physicalScreeningPhaseReadout
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.mul_const
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun j _ ↦
    (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))

theorem unitTorus_dist_le_half (x y : UnitTorus) : dist x y ≤ 1/2 := by
  apply (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1/2)).2
  intro j
  rw [dist_eq_norm]
  simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := x j-y j) one_ne_zero

theorem physicalFullScreeningPhase_eq_of_no_global_hole
    {Ω J : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (p : Ω × UnitTorusCandidate)
    (h : p.2 ∉ hasLocalUncoveredCandidatePoint q 0 1) :
    physicalFullScreeningPhase m hm q U σ g s f p =
      physicalCandidateOnlyPhase m hm q U σ g s f p := by
  apply congrArg (physicalScreeningPhaseReadout m hm σ g s f)
  apply physicalFullScreeningSection_operator_eq_of_covered
  intro x
  by_contra! hAll
  exact h ⟨x,Metric.mem_closedBall.mpr ((unitTorus_dist_le_half x 0).trans (by norm_num)), hAll⟩

set_option maxHeartbeats 600000 in
theorem norm_physicalFullScreeningPhase_integral_sub_candidateOnly_of_coverage
    {Ω J : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (L B : ℝ) (hB : 0 < B) (hWidth : q.width = B*q.radius) (hSmall : q.width ≤ 8) :
    let ν := poissonCandidates unitTorusMarkedCentreLaw (q.poissonRate L)
    let F := physicalFullScreeningPhase m hm q U σ g s f
    let H := physicalCandidateOnlyPhase m hm q U σ g s f
    ‖(∫ p, F p ∂P.prod ν)-(∫ p, H p ∂P.prod ν)‖ ≤
      2*((11*(1/(q.width/16)))^4*Real.exp (-((B/8)^4*L^2))) := by
  intro ν F H
  let D := hasLocalUncoveredCandidatePoint q 0 1
  let E := toMeasurable ν D
  let R : Set (Ω × UnitTorusCandidate) := univ ×ˢ E
  have hRm : MeasurableSet R := MeasurableSet.univ.prod (measurableSet_toMeasurable _ _)
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hFM : Measurable F := measurable_physicalFullScreeningPhase m hm q U σ g s f
  have hHM : Measurable H := measurable_physicalCandidateOnlyPhase m hm q U σ g s f
  have hFB (p : Ω × UnitTorusCandidate) : ‖F p‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
      (fun u v ↦ (physicalFullScreeningSection m hm q U).operator_inner_symmetric p u v)
  have hHB (p : Ω × UnitTorusCandidate) : ‖H p‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _
      (fun u v ↦ (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric p u v)
  have hFI : Integrable F (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    hFM.aestronglyMeasurable (ae_of_all _ hFB)
  have hHI : Integrable H (P.prod ν) := (integrable_const (1 : ℝ)).mono'
    hHM.aestronglyMeasurable (ae_of_all _ hHB)
  have hPoint (p : Ω × UnitTorusCandidate) :
      ‖F p-H p‖ ≤ R.indicator (fun _ ↦ (2 : ℝ)) p := by
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp]
      exact (norm_sub_le _ _).trans ((add_le_add (hFB p) (hHB p)).trans_eq (by norm_num))
    · have hD : p.2 ∉ D := fun h ↦ hp ⟨mem_univ _,subset_toMeasurable ν D h⟩
      have hEq : F p = H p := physicalFullScreeningPhase_eq_of_no_global_hole m hm q U σ g s f p hD
      rw [hEq,sub_self,norm_zero,indicator_of_not_mem hp]
  have hCover := poissonCandidates_local_uncovered_bound q L B 1 0 hB hWidth hSmall
    (by linarith only [hSmall])
  have hMass : (P.prod ν).real R ≤ (11*(1/(q.width/16)))^4*Real.exp (-((B/8)^4*L^2)) := by
    rw [Measure.real_def,show R = univ ×ˢ E from rfl, Measure.prod_prod,measure_univ,
      one_mul,show ν E = ν D from measure_toMeasurable D]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hCover
  rw [← integral_sub hFI hHI]
  calc
    _ ≤ ∫ p, R.indicator (fun _ ↦ (2 : ℝ)) p ∂P.prod ν :=
      norm_integral_le_of_norm_le ((integrable_const _).indicator hRm) (ae_of_all _ hPoint)
    _ = (P.prod ν).real R * 2 := by rw [integral_indicator_const _ hRm,smul_eq_mul]
    _ ≤ _ := by linarith only [hMass]

end FixedMass
