import FixedMass.PhysicalScreeningHistoryScore
import FixedMass.PhysicalSharedActivation

/-! Conditional fresh marks for a physical screening stage with two
private lists and a common exterior list. -/

open Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledStageMarks_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure PhysicalCoupledLocationStage where
  radius : ScreeningRadius
  leftCount : ℕ
  rightCount : ℕ
  commonCount : ℕ
  leftCentre : Fin leftCount → UnitTorus
  rightCentre : Fin rightCount → UnitTorus
  commonCentre : Fin commonCount → UnitTorus

namespace PhysicalCoupledLocationStage

def leftPrivate (s : PhysicalCoupledLocationStage) : ScreeningLocationStage :=
  ⟨s.radius,s.leftCount,s.leftCentre⟩

def rightPrivate (s : PhysicalCoupledLocationStage) : ScreeningLocationStage :=
  ⟨s.radius,s.rightCount,s.rightCentre⟩

def common (s : PhysicalCoupledLocationStage) : ScreeningLocationStage :=
  ⟨s.radius,s.commonCount,s.commonCentre⟩

def left (s : PhysicalCoupledLocationStage) : ScreeningLocationStage :=
  ⟨s.radius,s.leftCount+s.commonCount,Fin.addCases s.leftCentre s.commonCentre⟩

def right (s : PhysicalCoupledLocationStage) : ScreeningLocationStage :=
  ⟨s.radius,s.rightCount+s.commonCount,Fin.addCases s.rightCentre s.commonCentre⟩

abbrev Pattern (s : PhysicalCoupledLocationStage) :=
  ((Fin s.leftCount → Bool) × (Fin s.rightCount → Bool)) × (Fin s.commonCount → Bool)

abbrev Marks (s : PhysicalCoupledLocationStage) :=
  ((Fin s.leftCount → ℝ) × (Fin s.rightCount → ℝ)) × (Fin s.commonCount → ℝ)

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def pattern (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (u : s.Marks) : s.Pattern :=
  ((s.leftPrivate.activePattern m hm U p u.1.1,s.rightPrivate.activePattern m hm V q u.1.2),
    s.common.activePattern m hm U p u.2)

def weight (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (b : s.Pattern) : ℝ :=
  s.leftPrivate.activationWeight m hm U p b.1.1 * s.rightPrivate.activationWeight m hm V q b.1.2 *
    s.common.activationWeight m hm U p b.2

theorem leftWeight (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (p : Ω) (b : s.Pattern) :
    s.left.activationWeight m hm U p (Fin.addCases b.1.1 b.2) =
      s.leftPrivate.activationWeight m hm U p b.1.1 * s.common.activationWeight m hm U p b.2 := by
  unfold ScreeningLocationStage.activationWeight
  change (∏ i : Fin (s.leftCount+s.commonCount), _) = _
  rw [Fin.prod_univ_add]
  simp only [left,leftPrivate,common,Fin.addCases_left,Fin.addCases_right]

theorem rightWeight (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (V : ScreeningPotentialSection Ξ) (q : Ξ) (b : s.Pattern) :
    s.right.activationWeight m hm V q (Fin.addCases b.1.2 b.2) =
      s.rightPrivate.activationWeight m hm V q b.1.2 * s.common.activationWeight m hm V q b.2 := by
  unfold ScreeningLocationStage.activationWeight
  change (∏ i : Fin (s.rightCount+s.commonCount), _) = _
  rw [Fin.prod_univ_add]
  simp only [right,rightPrivate,common,Fin.addCases_left,Fin.addCases_right]

private theorem sum_activationWeight (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (p : Ω) :
    (∑ b : Fin s.count → Bool, s.activationWeight m hm U p b) = 1 := by
  let F (i : Fin s.count) (_ : ℝ) :=
    activationProbability s.radius.delta (screeningEnergy m hm s.radius U p (s.centre i))
  exact sum_independentBernoulliWeight F 0

theorem sum_right_private_weight (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (b : Fin s.leftCount → Bool) (z : Fin s.commonCount → Bool) :
    (∑ b' : Fin s.rightCount → Bool, s.weight m hm U V p q ((b,b'),z)) =
      s.left.activationWeight m hm U p (Fin.addCases b z) := by
  rw [s.leftWeight m hm U p ((b,fun _ ↦ false),z)]
  simp only [weight,← Finset.sum_mul,← Finset.mul_sum]
  have h : (∑ i : (Fin s.rightCount → Bool), s.rightPrivate.activationWeight m hm V q i) = 1 :=
    sum_activationWeight s.rightPrivate m hm V q
  rw [h,mul_one]

theorem sum_left_private_weight (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (b : Fin s.rightCount → Bool) (z : Fin s.commonCount → Bool)
    (hCommon : ∀ i, screeningEnergy m hm s.radius U p (s.commonCentre i) =
      screeningEnergy m hm s.radius V q (s.commonCentre i)) :
    (∑ b' : Fin s.leftCount → Bool, s.weight m hm U V p q ((b',b),z)) =
      s.right.activationWeight m hm V q (Fin.addCases b z) := by
  have hW : s.common.activationWeight m hm U p z = s.common.activationWeight m hm V q z := by
    unfold ScreeningLocationStage.activationWeight
    exact Finset.prod_congr rfl fun i _ ↦ by rw [show
      screeningEnergy m hm s.common.radius U p (s.common.centre i) =
        screeningEnergy m hm s.common.radius V q (s.common.centre i) from hCommon i]
  rw [s.rightWeight m hm V q ((fun _ ↦ false,b),z)]
  simp only [weight,hW,← Finset.sum_mul]
  have h : (∑ i : (Fin s.leftCount → Bool), s.leftPrivate.activationWeight m hm U p i) = 1 :=
    sum_activationWeight s.leftPrivate m hm U p
  rw [h,one_mul]

def finAppendPatternEquiv (n k : ℕ) :
    ((Fin n → Bool) × (Fin k → Bool)) ≃ (Fin (n+k) → Bool) where
  toFun p := Fin.addCases p.1 p.2
  invFun b := (fun i ↦ b (i.castAdd k),fun j ↦ b (j.natAdd n))
  left_inv p := Prod.ext (funext fun i ↦ by simp) (funext fun j ↦ by simp)
  right_inv b := by
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;> simp

theorem sum_weight_mul_left (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (F : (Fin s.left.count → Bool) → ℝ) :
    (∑ b : s.Pattern, s.weight m hm U V p q b*F (Fin.addCases b.1.1 b.2)) =
      ∑ b : Fin s.left.count → Bool, s.left.activationWeight m hm U p b*F b := by
  let e : s.Pattern ≃ (((Fin s.leftCount → Bool) × (Fin s.commonCount → Bool)) × (Fin s.rightCount → Bool)) :=
    ⟨fun b ↦ ((b.1.1,b.2),b.1.2),fun b ↦ ((b.1.1,b.2),b.1.2),fun _ ↦ rfl,fun _ ↦ rfl⟩
  calc
    _ = ∑ b : (((Fin s.leftCount → Bool) × (Fin s.commonCount → Bool)) × (Fin s.rightCount → Bool)),
      s.weight m hm U V p q ((b.1.1,b.2),b.1.2)*F (Fin.addCases b.1.1 b.1.2) :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∑ b : (Fin s.leftCount → Bool) × (Fin s.commonCount → Bool),
      s.left.activationWeight m hm U p (Fin.addCases b.1 b.2)*F (Fin.addCases b.1 b.2) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro b _
        change (∑ y : (Fin s.rightCount → Bool), s.weight m hm U V p q ((b.1,y),b.2)*
          F (Fin.addCases b.1 b.2)) = _
        rw [← Finset.sum_mul,s.sum_right_private_weight]
    _ = _ := Fintype.sum_equiv (finAppendPatternEquiv _ _) _ _ (fun _ ↦ rfl)

theorem sum_weight_mul_right (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (F : (Fin s.right.count → Bool) → ℝ)
    (hCommon : ∀ i, screeningEnergy m hm s.radius U p (s.commonCentre i) =
      screeningEnergy m hm s.radius V q (s.commonCentre i)) :
    (∑ b : s.Pattern, s.weight m hm U V p q b*F (Fin.addCases b.1.2 b.2)) =
      ∑ b : Fin s.right.count → Bool, s.right.activationWeight m hm V q b*F b := by
  let e : s.Pattern ≃ (((Fin s.rightCount → Bool) × (Fin s.commonCount → Bool)) × (Fin s.leftCount → Bool)) :=
    ⟨fun b ↦ ((b.1.2,b.2),b.1.1),fun b ↦ ((b.2,b.1.1),b.1.2),fun _ ↦ rfl,fun _ ↦ rfl⟩
  calc
    _ = ∑ b : (((Fin s.rightCount → Bool) × (Fin s.commonCount → Bool)) × (Fin s.leftCount → Bool)),
      s.weight m hm U V p q ((b.2,b.1.1),b.1.2)*F (Fin.addCases b.1.1 b.1.2) :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∑ b : (Fin s.rightCount → Bool) × (Fin s.commonCount → Bool),
      s.right.activationWeight m hm V q (Fin.addCases b.1 b.2)*F (Fin.addCases b.1 b.2) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro b _
        change (∑ y : (Fin s.leftCount → Bool), s.weight m hm U V p q ((y,b.1),b.2)*
          F (Fin.addCases b.1 b.2)) = _
        rw [← Finset.sum_mul,s.sum_left_private_weight m hm U V p q b.1 b.2 hCommon]
    _ = _ := Fintype.sum_equiv (finAppendPatternEquiv _ _) _ _ (fun _ ↦ rfl)

/-- Locality supplies equality of the shared inputs when the common
centres are beyond the pre-stage disagreement and testing reach. -/
theorem common_energy_eq_of_agree_outside (s : PhysicalCoupledLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (p : Ω) (q : Ξ) (z : UnitTorus) (R : ℝ)
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (q,x))
    (hFar : ∀ i, R+s.radius.width/2 < dist (s.commonCentre i) z) :
    ∀ i, screeningEnergy m hm s.radius U p (s.commonCentre i) =
      screeningEnergy m hm s.radius V q (s.commonCentre i) := by
  intro i
  apply screeningEnergy_eq_of_agree
  intro x hx
  apply hU
  have h := dist_triangle (s.commonCentre i) x z
  rw [dist_comm (s.commonCentre i) x] at h
  linarith only [h,Metric.mem_closedBall.mp hx,hFar i]

private theorem exists_forced_append_exterior
    {n k : ℕ} (a : Fin n → UnitTorus) (c : Fin k → UnitTorus)
    (b : Fin n → Bool) (d : Fin k → Bool) (z : UnitTorus) (R : ℝ)
    (ha : ∀ i, dist (a i) z ≤ R) (F : UnitTorus × ℝ → Prop) :
    (∃ i : Fin (n+k), R < dist (Fin.addCases a c i) z ∧
      F (Fin.addCases a c i,if (Fin.addCases b d i : Bool) then -1 else 2)) ↔
      ∃ i : Fin k, R < dist (c i) z ∧ F (c i,if d i then -1 else 2) := by
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.addCases (fun j hj ↦ ?_) (fun j hj ↦ ?_) i hi
    · have h : R < dist (a j) z := by simpa only [Fin.addCases_left] using hj.1
      exact ((not_le_of_gt h) (ha j)).elim
    · exact ⟨j,by simpa only [Fin.addCases_right] using hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨Fin.natAdd n i,by simpa only [Fin.addCases_right] using hi⟩

theorem sameEntries_forced_marked_exterior (s : PhysicalCoupledLocationStage) (b : s.Pattern)
    (z : UnitTorus) (R : ℝ)
    (hLeft : ∀ i, dist (s.leftCentre i) z ≤ R) (hRight : ∀ i, dist (s.rightCentre i) z ≤ R) :
    (restrictCandidates (screeningCentreRegion z R)ᶜ
      (s.left.marked (s.left.forcedMarks (Fin.addCases b.1.1 b.2)))).sameEntries
      (restrictCandidates (screeningCentreRegion z R)ᶜ
        (s.right.marked (s.right.forcedMarks (Fin.addCases b.1.2 b.2)))) := by
  intro F
  rw [exists_restrictCandidates_iff,exists_restrictCandidates_iff]
  change (∃ i : Fin (s.leftCount+s.commonCount),
      ¬dist (Fin.addCases s.leftCentre s.commonCentre i) z ≤ R ∧
        F (Fin.addCases s.leftCentre s.commonCentre i,if (Fin.addCases b.1.1 b.2 i : Bool) then -1 else 2)) ↔
    (∃ i : Fin (s.rightCount+s.commonCount),
      ¬dist (Fin.addCases s.rightCentre s.commonCentre i) z ≤ R ∧
        F (Fin.addCases s.rightCentre s.commonCentre i,if (Fin.addCases b.1.2 b.2 i : Bool) then -1 else 2))
  simp_rw [not_le]
  exact (exists_forced_append_exterior s.leftCentre s.commonCentre b.1.1 b.2 z R hLeft F).trans
    (exists_forced_append_exterior s.rightCentre s.commonCentre b.1.2 b.2 z R hRight F).symm

theorem advanceForced_eq_outside (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ)
    (b : s.Pattern) (z : UnitTorus) (R : ℝ)
    (hLeft : ∀ i, dist (s.leftCentre i) z ≤ R) (hRight : ∀ i, dist (s.rightCentre i) z ≤ R)
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (q,x)) :
    ∀ x : UnitTorus, R+s.radius.inputReach < dist x z →
      (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2)).value (p,x) =
        (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2)).value (q,x) := by
  let a (i : Fin 1) : ScreeningStep Ω :=
    ⟨s.radius,fun _ ↦ s.left.marked (s.left.forcedMarks (Fin.addCases b.1.1 b.2)),measurable_const⟩
  let c (i : Fin 1) : ScreeningStep Ξ :=
    ⟨s.radius,fun _ ↦ s.right.marked (s.right.forcedMarks (Fin.addCases b.1.2 b.2)),measurable_const⟩
  have hInput : screeningScheduleInputReach (fun i ↦ (a i).radius) = s.radius.inputReach := by
    simp [screeningScheduleInputReach,a]
  intro x hx
  have h := physicalScreeningPath_ofFn_eq_outside_of_sameEntries m hm U V a c p q z R
    (fun _ ↦ rfl) (fun _ ↦ s.sameEntries_forced_marked_exterior b z R hLeft hRight) hU x
    (by simpa only [hInput] using hx)
  simpa only [a,c,List.ofFn_succ,List.ofFn_zero,physicalScreeningPath,ScreeningPotentialSection.advanceFixedPattern] using h

def markLaw (s : PhysicalCoupledLocationStage) : Measure s.Marks :=
  ((Measure.pi fun _ : Fin s.leftCount ↦ ActivationDecisionTree.uniformMark).prod
    (Measure.pi fun _ : Fin s.rightCount ↦ ActivationDecisionTree.uniformMark)).prod
      (Measure.pi fun _ : Fin s.commonCount ↦ ActivationDecisionTree.uniformMark)

instance markLaw_isProbabilityMeasure (s : PhysicalCoupledLocationStage) : IsProbabilityMeasure s.markLaw := by
  have h (n : ℕ) : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ ActivationDecisionTree.uniformMark) := by
    constructor
    rw [Measure.pi_univ]
    simp
  letI := h s.leftCount
  letI := h s.rightCount
  letI := h s.commonCount
  exact inferInstanceAs (IsProbabilityMeasure
    (((Measure.pi fun _ : Fin s.leftCount ↦ ActivationDecisionTree.uniformMark).prod
      (Measure.pi fun _ : Fin s.rightCount ↦ ActivationDecisionTree.uniformMark)).prod
        (Measure.pi fun _ : Fin s.commonCount ↦ ActivationDecisionTree.uniformMark)))

theorem measurableSet_pattern_fiber (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ) (b : s.Pattern) :
    MeasurableSet {u : s.Marks | s.pattern m hm U V p q u = b} := by
  have hFiber : {u : s.Marks | s.pattern m hm U V p q u = b} =
      ({u | s.leftPrivate.activePattern m hm U p u = b.1.1} ×ˢ
        {u | s.rightPrivate.activePattern m hm V q u = b.1.2}) ×ˢ
          {u | s.common.activePattern m hm U p u = b.2} := by
    rcases b with ⟨⟨b₀,b₁⟩,b₂⟩
    ext u
    simp only [pattern,mem_setOf_eq,Prod.mk.injEq,mem_prod]
  rw [hFiber]
  exact ((measurableSet_stagePatternFiber s.leftPrivate m hm U p b.1.1).prod
    (measurableSet_stagePatternFiber s.rightPrivate m hm V q b.1.2)).prod
      (measurableSet_stagePatternFiber s.common m hm U p b.2)

theorem measure_pattern_fiber (s : PhysicalCoupledLocationStage) (m : ℝ) (hm : 0 < m)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (p : Ω) (q : Ξ) (b : s.Pattern) :
    s.markLaw {u | s.pattern m hm U V p q u = b} = ENNReal.ofReal (s.weight m hm U V p q b) := by
  have hFiber : {u : s.Marks | s.pattern m hm U V p q u = b} =
      ({u | s.leftPrivate.activePattern m hm U p u = b.1.1} ×ˢ
        {u | s.rightPrivate.activePattern m hm V q u = b.1.2}) ×ˢ
          {u | s.common.activePattern m hm U p u = b.2} := by
    rcases b with ⟨⟨b₀,b₁⟩,b₂⟩
    ext u
    simp only [pattern,mem_setOf_eq,Prod.mk.injEq,mem_prod]
  have hL : (Measure.pi fun _ : Fin s.leftCount ↦ ActivationDecisionTree.uniformMark)
        {u : Fin s.leftCount → ℝ | s.leftPrivate.activePattern m hm U p u = b.1.1} =
      ENNReal.ofReal (s.leftPrivate.activationWeight m hm U p b.1.1) :=
    measure_stagePatternFiber s.leftPrivate m hm U p b.1.1
  have hR : (Measure.pi fun _ : Fin s.rightCount ↦ ActivationDecisionTree.uniformMark)
        {u : Fin s.rightCount → ℝ | s.rightPrivate.activePattern m hm V q u = b.1.2} =
      ENNReal.ofReal (s.rightPrivate.activationWeight m hm V q b.1.2) :=
    measure_stagePatternFiber s.rightPrivate m hm V q b.1.2
  have hC : (Measure.pi fun _ : Fin s.commonCount ↦ ActivationDecisionTree.uniformMark)
        {u : Fin s.commonCount → ℝ | s.common.activePattern m hm U p u = b.2} =
      ENNReal.ofReal (s.common.activationWeight m hm U p b.2) :=
    measure_stagePatternFiber s.common m hm U p b.2
  rw [hFiber,markLaw,Measure.prod_prod,Measure.prod_prod]
  refine Eq.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) hL hR) hC) ?_
  rw [weight,ENNReal.ofReal_mul (mul_nonneg (s.leftPrivate.activationWeight_nonneg m hm U p b.1.1)
      (s.rightPrivate.activationWeight_nonneg m hm V q b.1.2)),
    ENNReal.ofReal_mul (s.leftPrivate.activationWeight_nonneg m hm U p b.1.1)]

end PhysicalCoupledLocationStage
end FixedMass
