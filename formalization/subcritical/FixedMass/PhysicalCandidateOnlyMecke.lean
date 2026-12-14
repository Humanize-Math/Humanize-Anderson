import FixedMass.PhysicalCandidateOnlyPhase
import FixedMass.PoissonInsertionJoint

/-! The marked Poisson intensity derivative of the actual nonreal
last-stage candidate-only phase. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCandidateOnlyMecke_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def physicalCandidateOnlyPhase {J : Type*} (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (p : Ω × UnitTorusCandidate) : ℂ :=
  physicalScreeningPhaseReadout m hm σ g s f ((physicalCandidateOnlyScreening m hm q U).operator p)

theorem norm_physicalScreeningPhaseReadout_le_one {J : Type*} (m : ℝ) (hm : 0 < m)
    {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g) (s : Finset J) (f : J → UnitTorusL2)
    (U : UnitTorusOperator) (hU : ∀ u v, ⟪U u,v⟫_ℂ = ⟪u,U v⟫_ℂ) :
    ‖physicalScreeningPhaseReadout m hm σ g s f U‖ ≤ 1 := by
  have hSym (u v : UnitTorusL2) : ⟪(-U) u,v⟫_ℂ = ⟪u,(-U) v⟫_ℂ := by
    simp only [ContinuousLinearMap.neg_apply,inner_neg_left,inner_neg_right,hU]
  have hZero (u v : UnitTorusL2) : ⟪(0 : UnitTorusOperator) u,v⟫_ℂ = ⟪u,(0 : UnitTorusOperator) v⟫_ℂ := by simp
  have h := norm_localGaussianPhase_le_one m hm (-U) 0 hSym hZero hσ (le_refl (0 : ℝ)) hg s f
    (z := 0) (by simp)
  simpa only [localGaussianPhase,localGaussianPotential,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero,
    physicalScreeningPhaseReadout,terminalShiftedInverse,localDamping,add_zero] using h

theorem physicalCandidateOnlyPhase_eq_of_region_eq {J : Type*} (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (p : Ω) (w w' : UnitTorusCandidate)
    (h : physicalActiveCandidateRegion m hm q U (p,w) = physicalActiveCandidateRegion m hm q U (p,w')) :
    physicalCandidateOnlyPhase m hm q U σ g s f (p,w) = physicalCandidateOnlyPhase m hm q U σ g s f (p,w') := by
  let A := physicalCandidateOnlyScreening m hm q U
  have hValue (x : UnitTorus) : A.value ((p,w),x) = A.value ((p,w'),x) := by
    dsimp only [A,physicalCandidateOnlyScreening,physicalCandidateOnlyIncrement]
    by_cases hx : x ∈ physicalActiveCandidateRegion m hm q U (p,w)
    · have hx' : x ∈ physicalActiveCandidateRegion m hm q U (p,w') := h ▸ hx
      rw [if_pos hx,if_pos hx']
    · have hx' : x ∉ physicalActiveCandidateRegion m hm q U (p,w') := h ▸ hx
      rw [if_neg hx,if_neg hx']
  have hOperator : A.operator (p,w) = A.operator (p,w') := by
    apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    filter_upwards [A.operator_coe (p,w) u,A.operator_coe (p,w') u] with x h₁ h₂
    rw [h₁,h₂,hValue]
  exact congrArg (physicalScreeningPhaseReadout m hm σ g s f) hOperator

theorem integral_insert_mark_physicalCandidateOnlyPhase {J : Type*} (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (p : Ω) (w : UnitTorusCandidate) (x : UnitTorus) :
    let θ := activationProbability q.delta (screeningEnergy m hm q U p x)
    let H := physicalCandidateOnlyPhase m hm q U σ g s f
    (∫ b, H (p,insertCandidate (x,b) w) - H (p,w) ∂ActivationDecisionTree.uniformMark) =
      (θ : ℂ)*(H (p,insertCandidate (x,-1) w) - H (p,w)) := by
  intro θ H
  classical
  let R (w : UnitTorusCandidate) := physicalActiveCandidateRegion m hm q U (p,w)
  let d := H (p,insertCandidate (x,-1) w) - H (p,w)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨activationProfile_nonneg _,activationProfile_le_one _⟩
  have hForce : R (insertCandidate (x,-1) w) = R w ∪ Metric.closedBall x (2*q.width) := by
    exact (physicalActiveCandidateRegion_insert m hm q U p w x (-1)).trans
      (if_pos ((by norm_num : (-1 : ℝ) ≤ 0).trans hθ.1))
  have hEq (b : ℝ) : H (p,insertCandidate (x,b) w) - H (p,w) = (Iic θ).indicator (fun _ ↦ d) b := by
    by_cases hb : b ≤ θ
    · have hRegion : R (insertCandidate (x,b) w) = R (insertCandidate (x,-1) w) :=
        (physicalActiveCandidateRegion_insert m hm q U p w x b).trans ((if_pos hb).trans hForce.symm)
      have hPhase : H (p,insertCandidate (x,b) w) = H (p,insertCandidate (x,-1) w) :=
        physicalCandidateOnlyPhase_eq_of_region_eq m hm q U σ g s f p _ _ hRegion
      rw [hPhase,indicator_of_mem (show b ∈ Iic θ from hb)]
    · have hRegion : R (insertCandidate (x,b) w) = R w :=
        (physicalActiveCandidateRegion_insert m hm q U p w x b).trans (if_neg hb)
      have hPhase : H (p,insertCandidate (x,b) w) = H (p,w) :=
        physicalCandidateOnlyPhase_eq_of_region_eq m hm q U σ g s f p _ _ hRegion
      rw [hPhase,sub_self,indicator_of_not_mem (show b ∉ Iic θ from hb)]
  rw [integral_congr_ae (ae_of_all _ hEq),integral_indicator_const _ measurableSet_Iic,
    uniformMark_real_Iic θ hθ,Complex.real_smul]

set_option maxHeartbeats 1300000 in
theorem hasDerivAt_physicalCandidateOnlyPhase_intensity {J : Type*} (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) {σ g : ℝ} (hσ : 0 < σ) (hg : 0 < g)
    (s : Finset J) (f : J → UnitTorusL2) (p : Ω) (L : ℝ) (v : ℝ≥0) :
    let rate := q.poissonRate L
    let ν := poissonCandidates unitTorusMarkedCentreLaw (v*rate)
    let θ (x : UnitTorus) := activationProbability q.delta (screeningEnergy m hm q U p x)
    let H (w : UnitTorusCandidate) := physicalCandidateOnlyPhase m hm q U σ g s f (p,w)
    let a (n : ℕ) := ∫ u, H (candidateMk n u) ∂Measure.pi (fun _ : Fin n ↦ unitTorusMarkedCentreLaw)
    HasDerivAt (fun v : ℝ ↦ poissonSeries a (v*(rate : ℝ)))
      (((rate : ℝ) : ℂ) * ∫ x, ∫ w, (θ x : ℂ)*(H (insertCandidate (x,-1) w) - H w) ∂ν)
      (v : ℝ) := by
  intro rate ν θ H a
  let μ : Measure (UnitTorus × ℝ) := unitTorusMarkedCentreLaw
  let ρ := ActivationDecisionTree.uniformMark
  let Mon (z : (UnitTorus × ℝ) × UnitTorusCandidate) := H (insertCandidate z.1 z.2) - H z.2
  have hH : Measurable H := (measurable_physicalCandidateOnlyPhase m hm q U σ g s f).comp
    (measurable_const.prodMk measurable_id)
  have hB (w : UnitTorusCandidate) : ‖H w‖ ≤ 1 :=
    norm_physicalScreeningPhaseReadout_le_one m hm hσ hg s f _ (fun u v ↦
      (physicalCandidateOnlyScreening m hm q U).operator_inner_symmetric (p,w) u v)
  have hM : Measurable Mon :=
    (hH.comp (measurable_insertCandidate_joint ((0 : UnitTorus),0))).sub (hH.comp measurable_snd)
  have hMon (z : (UnitTorus × ℝ) × UnitTorusCandidate) : ‖Mon z‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hB _) (hB _)).trans_eq (by norm_num))
  letI : IsProbabilityMeasure ν := poissonCandidates_isProbabilityMeasure unitTorusMarkedCentreLaw _
  have hI : Integrable Mon (μ.prod ν) :=
    (integrable_const (2 : ℝ)).mono' hM.aestronglyMeasurable (ae_of_all _ hMon)
  have hSwap (x : UnitTorus) :
      (∫ b, ∫ w, Mon ((x,b),w) ∂ν ∂ρ) = ∫ w, ∫ b, Mon ((x,b),w) ∂ρ ∂ν := by
    let e (z : ℝ × UnitTorusCandidate) := ((x,z.1),z.2)
    have he : Measurable e := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hIx : Integrable (Mon ∘ e) (ρ.prod ν) := (integrable_const (2 : ℝ)).mono'
      (hM.comp he).aestronglyMeasurable (ae_of_all _ fun z ↦ hMon (e z))
    change Integrable (uncurry fun b w ↦ Mon ((x,b),w)) (ρ.prod ν) at hIx
    exact integral_integral_swap hIx
  have hInt : (∫ z, ∫ w, Mon (z,w) ∂ν ∂μ) =
      ∫ x, ∫ w, (θ x : ℂ)*(H (insertCandidate (x,-1) w) - H w) ∂ν := by
    change (∫ z, ∫ w, Mon (z,w) ∂ν ∂(volume : Measure UnitTorus).prod ρ) = _
    rw [integral_prod _ hI.integral_prod_left]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ (hSwap x).trans (integral_congr_ae (ae_of_all _ fun w ↦
      integral_insert_mark_physicalCandidateOnlyPhase m hm q U σ g s f p w x))
  have h := hasDerivAt_poissonCandidates_integrated_insert unitTorusMarkedCentreLaw H hH.stronglyMeasurable hB (v*rate)
  change HasDerivAt (poissonSeries a) (∫ z, ∫ w, Mon (z,w) ∂ν ∂μ) ((v*rate : ℝ≥0) : ℝ) at h
  rw [hInt] at h
  have hLinear := (hasDerivAt_id (v : ℝ)).mul_const (rate : ℝ)
  have hComp := h.scomp (v : ℝ) hLinear
  simpa only [id_eq,NNReal.coe_mul,one_mul,Complex.real_smul] using hComp

end FixedMass
