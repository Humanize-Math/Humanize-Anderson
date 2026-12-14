import FixedMass.PhysicalCandidateOnlyInsertion
import FixedMass.QuadraticTightnessModifiedBoundary
import FixedMass.PhysicalInverseLocalAnalytic
import FixedMass.PhysicalInverseLocalDamping
import FixedMass.ScreeningComparisonForm

/-! The genuine bounded-potential phase at a last partial stage, before
restoring its uncovered-set correction. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators Classical ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalCandidateOnlyPhase_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 850000 in
theorem measurableSet_physicalActiveCandidateRegion_joint
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) :
    MeasurableSet {z : (Ω × UnitTorusCandidate) × UnitTorus |
      z.2 ∈ physicalActiveCandidateRegion m hm q U z.1} := by
  let Z := (Ω × UnitTorusCandidate) × UnitTorus
  let c (j : ℕ) (z : Z) := candidateAt ((0 : UnitTorus),0) j z.1.2
  let A (j : ℕ) := {z : Z | j < z.1.2.1} ∩
    {z : Z | (c j z).2 ≤ activationProbability q.delta (screeningEnergy m hm q U z.1.1 (c j z).1)} ∩
      {z : Z | dist z.2 (c j z).1 ≤ 2*q.width}
  have hC (j : ℕ) : Measurable (c j) :=
    (measurable_candidateAt ((0 : UnitTorus),0) j).comp (measurable_snd.comp measurable_fst)
  have hA (j : ℕ) : MeasurableSet (A j) := by
    have hLen : Measurable (fun z : Z ↦ z.1.2.1) :=
      measurable_candidate_length.comp (measurable_snd.comp measurable_fst)
    let e (z : Z) := (z.1.1,(c j z).1)
    have he : Measurable e := (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (hC j))
    let F (z : Ω × UnitTorus) := screeningEnergy m hm q U z.1 z.2
    have hF : Measurable F := measurable_screeningEnergy m hm q U
    have hEnergy : Measurable (F ∘ e) := hF.comp he
    exact ((measurableSet_lt measurable_const hLen).inter
      (measurableSet_le (measurable_snd.comp (hC j))
        ((activationProbability_continuous q.delta).measurable.comp hEnergy))).inter
      (measurableSet_le (continuous_dist.measurable.comp (measurable_snd.prodMk
        (measurable_fst.comp (hC j)))) measurable_const)
  have hEq : {z : Z | z.2 ∈ physicalActiveCandidateRegion m hm q U z.1} = ⋃ j, A j := by
    ext z
    constructor
    · rintro ⟨j,h₁,h₂⟩
      exact mem_iUnion.mpr ⟨j.1,by simpa only [A,c,mem_inter_iff,mem_setOf_eq,candidateAt,dif_pos j.isLt]
        using ⟨⟨j.isLt,h₁⟩,h₂⟩⟩
    · intro hz
      obtain ⟨j,⟨hj,h₁⟩,h₂⟩ := mem_iUnion.mp hz
      have hj' : j < z.1.2.1 := hj
      exact ⟨⟨j,hj'⟩, by simpa only [c,candidateAt,mem_setOf_eq,dif_pos hj'] using h₁,
        by simpa only [c,candidateAt,mem_setOf_eq,dif_pos hj'] using h₂⟩
  rw [hEq]
  exact MeasurableSet.iUnion hA

theorem measurableSet_physicalActiveCandidateRegion
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection Ω)
    (p : Ω × UnitTorusCandidate) : MeasurableSet (physicalActiveCandidateRegion m hm q U p) := by
  have hP : Measurable (fun x : UnitTorus ↦ (p,x)) := measurable_const.prodMk measurable_id
  exact hP (measurableSet_physicalActiveCandidateRegion_joint m hm q U)

def physicalCandidateOnlyIncrement (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) : ScreeningPotentialSection (Ω × UnitTorusCandidate) where
  value z := if z.2 ∈ physicalActiveCandidateRegion m hm q U z.1 then 2*q.radius⁻¹^2 else 0
  measurable_value := Measurable.ite (measurableSet_physicalActiveCandidateRegion_joint m hm q U)
    measurable_const measurable_const
  bound := 2*q.radius⁻¹^2
  bound_nonneg := by positivity
  abs_le_bound z := by
    split_ifs
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]
      positivity

def physicalCandidateOnlyScreening (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) : ScreeningPotentialSection (Ω × UnitTorusCandidate) where
  value z := U.value (z.1.1,z.2) - (physicalCandidateOnlyIncrement m hm q U).value z
  measurable_value := (U.measurable_value.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
    (physicalCandidateOnlyIncrement m hm q U).measurable_value
  bound := U.bound + (physicalCandidateOnlyIncrement m hm q U).bound
  bound_nonneg := add_nonneg U.bound_nonneg (physicalCandidateOnlyIncrement m hm q U).bound_nonneg
  abs_le_bound z := (abs_sub _ _).trans (add_le_add (U.abs_le_bound _)
    ((physicalCandidateOnlyIncrement m hm q U).abs_le_bound z))

theorem physicalCandidateOnlyScreening_operator (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (p : Ω × UnitTorusCandidate) :
    (physicalCandidateOnlyScreening m hm q U).operator p =
      U.operator p.1 - (physicalCandidateOnlyIncrement m hm q U).operator p := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.sub_apply]
  apply Lp.ext
  filter_upwards [(physicalCandidateOnlyScreening m hm q U).operator_coe p f,U.operator_coe p.1 f,
    (physicalCandidateOnlyIncrement m hm q U).operator_coe p f,
    Lp.coeFn_sub (U.operator p.1 f) ((physicalCandidateOnlyIncrement m hm q U).operator p f)]
      with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃]
  change (((U.value (p.1,x) - (physicalCandidateOnlyIncrement m hm q U).value (p,x) : ℝ) : ℂ) * f x) =
    (U.value (p.1,x) : ℂ) * f x - ((physicalCandidateOnlyIncrement m hm q U).value (p,x) : ℂ) * f x
  rw [Complex.ofReal_sub,sub_mul]

theorem physicalCandidateOnlyScreening_coercivity (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (p : Ω × UnitTorusCandidate) (hδ : 0 < q.delta)
    (hGap : physicalScreeningGapAt m hm q.radius_pos q.delta (U.operator p.1)) :
    physicalScaleCoercivity m 2 q.radius (-(physicalCandidateOnlyScreening m hm q U).operator p) := by
  intro u
  let A := physicalCandidateOnlyIncrement m hm q U
  have hPos : 0 ≤ (⟪(u : UnitTorusL2),A.operator p (u : UnitTorusL2)⟫_ℂ).re := by
    apply A.operator_inner_nonneg p
    intro x
    dsimp only [A,physicalCandidateOnlyIncrement]
    split_ifs <;> positivity
  have h0 := screeningComparisonPotential_coercive hm q.radius_pos hδ U p.1 hGap u
  rw [physicalCandidateOnlyScreening_operator]
  have hOp : boundedPerturbedDomainOperator m
      (-(U.operator p.1 - A.operator p) + ((2/q.radius^2 : ℝ) : ℂ) • 1) u =
      boundedPerturbedDomainOperator m (screeningComparisonPotential U p.1 q.radius) u +
        A.operator p (u : UnitTorusL2) := by
    simp only [boundedPerturbedDomainOperator_apply,screeningComparisonPotential,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.sub_apply]
    abel
  rw [hOp,inner_add_right,Complex.add_re]
  exact h0.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hPos) (sq_nonneg _))

def physicalScreeningPhaseReadout {J : Type*} (m : ℝ) (hm : 0 < m) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) (U : UnitTorusOperator) : ℂ :=
  Complex.exp ((g⁻¹ : ℂ)*(∑ j ∈ s, ⟪f j,terminalShiftedInverse m hm σ U (f j)⟫_ℂ)*Complex.I)

theorem measurable_physicalCandidateOnlyPhase {J : Type*} (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (σ g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) :
    Measurable (fun p ↦ physicalScreeningPhaseReadout m hm σ g s f
      ((physicalCandidateOnlyScreening m hm q U).operator p)) := by
  let A := physicalCandidateOnlyScreening m hm q U
  have hR := measurable_terminalShiftedInverse_of_apply m hm σ A.operator A.bound_nonneg
    A.operator_norm_le A.operator_measurable
  unfold physicalScreeningPhaseReadout
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.mul_const
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun j _ ↦ (innerSL ℂ (f j)).measurable.comp (hR.apply_continuousLinearMap (f j))

end FixedMass
