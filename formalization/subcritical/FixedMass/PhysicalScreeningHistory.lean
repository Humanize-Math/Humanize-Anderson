import FixedMass.ScreeningPhysicalPath

/-! Conditional activation histories with the actual screening increment. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalScreeningHistory_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- A screening stage with its number of candidates and centres fixed. -/
structure ScreeningLocationStage where
  radius : ScreeningRadius
  count : ℕ
  centre : Fin count → UnitTorus

namespace ScreeningLocationStage

def marked (s : ScreeningLocationStage) (u : Fin s.count → ℝ) : UnitTorusCandidate :=
  candidateMk s.count (fun i ↦ (s.centre i, u i))

def forcedMarks (s : ScreeningLocationStage) (b : Fin s.count → Bool) : Fin s.count → ℝ :=
  fun i ↦ if b i then -1 else 2

def activePattern {Ω : Type*} [MeasurableSpace Ω]
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (ω : Ω) (u : Fin s.count → ℝ) : Fin s.count → Bool :=
  fun i ↦ decide (u i ≤ activationProbability s.radius.delta (screeningEnergy m hm s.radius U ω (s.centre i)))

private theorem activationProbability_bounds (δ e : ℝ) : 0 ≤ activationProbability δ e ∧ activationProbability δ e ≤ 1 :=
  ⟨activationProfile_nonneg _, activationProfile_le_one _⟩

theorem forcedMarks_active_iff (s : ScreeningLocationStage) (b : Fin s.count → Bool)
    (e : UnitTorus → ℝ) (i : Fin s.count) :
    s.forcedMarks b i ≤ activationProbability s.radius.delta (e (s.centre i)) ↔ b i = true := by
  have h := activationProbability_bounds s.radius.delta (e (s.centre i))
  cases hi : b i with
  | false => simp [forcedMarks, hi, show ¬ (2 : ℝ) ≤ activationProbability s.radius.delta (e (s.centre i)) by linarith [h.2]]
  | true => simp [forcedMarks, hi, show (-1 : ℝ) ≤ activationProbability s.radius.delta (e (s.centre i)) by linarith [h.1]]

theorem addScreeningPotential_forced_eq (s : ScreeningLocationStage) (b : Fin s.count → Bool)
    (e₁ e₂ : UnitTorus → ℝ) :
    addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre (s.forcedMarks b) e₁ =
    addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre (s.forcedMarks b) e₂ := by
  classical
  have h : screeningRegion s.radius.width s.radius.delta s.centre (s.forcedMarks b) e₁ =
      screeningRegion s.radius.width s.radius.delta s.centre (s.forcedMarks b) e₂ := by
    ext z
    simp only [screeningRegion, mem_setOf_eq, forcedMarks_active_iff]
  funext z
  unfold addScreeningPotential
  exact if_congr (Iff.of_eq (congrArg (fun A : Set UnitTorus ↦ z ∈ A) h)) rfl rfl

theorem physicalScreeningIncrement_eq_activePattern {Ω : Type*} [MeasurableSpace Ω]
    (s : ScreeningLocationStage) (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (ω : Ω) (u : Fin s.count → ℝ) (z : UnitTorus) :
    physicalScreeningIncrement m hm s.radius U (fun _ ↦ s.marked u) (ω, z) =
      physicalScreeningIncrement m hm s.radius U
        (fun _ ↦ s.marked (s.forcedMarks (s.activePattern m hm U ω u))) (ω, z) := by
  classical
  let e := screeningEnergy m hm s.radius U ω
  let b := s.activePattern m hm U ω u
  have hSet : screeningRegion s.radius.width s.radius.delta s.centre u e =
      screeningRegion s.radius.width s.radius.delta s.centre (s.forcedMarks b) e := by
    ext x
    simp only [screeningRegion, mem_setOf_eq, forcedMarks_active_iff, b, activePattern, decide_eq_true_eq, e]
  change addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre u e z =
      addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre (s.forcedMarks b) e z
  unfold addScreeningPotential
  exact if_congr (Iff.of_eq (congrArg (fun A : Set UnitTorus ↦ z ∈ A) hSet)) rfl rfl

end ScreeningLocationStage

/-- The complete Boolean history, with finitely many candidates per stage. -/
def ScreeningLocationHistory : List ScreeningLocationStage → Type
  | [] => Unit
  | s :: ss => (Fin s.count → Bool) × ScreeningLocationHistory ss

/-- Conditional fresh marks for the fixed locations at every stage. -/
def ScreeningLocationMarks : List ScreeningLocationStage → Type
  | [] => Unit
  | s :: ss => (Fin s.count → ℝ) × ScreeningLocationMarks ss

instance screeningLocationMarksMeasurable : (ss : List ScreeningLocationStage) →
    MeasurableSpace (ScreeningLocationMarks ss)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | s :: ss =>
    letI := screeningLocationMarksMeasurable ss
    inferInstanceAs (MeasurableSpace ((Fin s.count → ℝ) × ScreeningLocationMarks ss))

def screeningLocationMarksMeasure : (ss : List ScreeningLocationStage) → Measure (ScreeningLocationMarks ss)
  | [] => Measure.dirac ()
  | s :: ss => (Measure.pi (fun _ : Fin s.count ↦ ActivationDecisionTree.uniformMark)).prod
    (screeningLocationMarksMeasure ss)

instance screeningLocationMarksMeasureProbability : (ss : List ScreeningLocationStage) →
    IsProbabilityMeasure (screeningLocationMarksMeasure ss)
  | [] => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | s :: ss =>
    letI := screeningLocationMarksMeasureProbability ss
    inferInstanceAs (IsProbabilityMeasure ((Measure.pi (fun _ : Fin s.count ↦ ActivationDecisionTree.uniformMark)).prod
      (screeningLocationMarksMeasure ss)))

instance screeningLocationHistoryFintype : (ss : List ScreeningLocationStage) → Fintype (ScreeningLocationHistory ss)
  | [] => inferInstanceAs (Fintype Unit)
  | s :: ss =>
    letI := screeningLocationHistoryFintype ss
    inferInstanceAs (Fintype ((Fin s.count → Bool) × ScreeningLocationHistory ss))

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def screeningLocationHistorySteps : (ss : List ScreeningLocationStage) → ScreeningLocationHistory ss → List (ScreeningStep Ω)
  | [], _ => []
  | s :: ss, b => ⟨s.radius, fun _ ↦ s.marked (s.forcedMarks b.1), measurable_const⟩ ::
      screeningLocationHistorySteps ss b.2

def screeningLocationMarkedSteps : (ss : List ScreeningLocationStage) → ScreeningLocationMarks ss → List (ScreeningStep Ω)
  | [], _ => []
  | s :: ss, u => ⟨s.radius, fun _ ↦ s.marked u.1, measurable_const⟩ ::
      screeningLocationMarkedSteps ss u.2

def ScreeningPotentialSection.advanceFixedPattern (U : ScreeningPotentialSection Ω)
    (m : ℝ) (hm : 0 < m) (s : ScreeningLocationStage) (b : Fin s.count → Bool) : ScreeningPotentialSection Ω :=
  U.advance m hm s.radius (fun _ ↦ s.marked (s.forcedMarks b)) measurable_const

theorem screeningLocationHistorySteps_value_sub_initial_eq
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (ω : Ω) (η : Ξ) (z : UnitTorus) :
    (physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)).value (ω,z) - U.value (ω,z) =
    (physicalScreeningPath m hm V (screeningLocationHistorySteps ss b)).value (η,z) - V.value (η,z) := by
  induction ss generalizing U V with
  | nil => simp [screeningLocationHistorySteps, physicalScreeningPath]
  | cons s ss ih =>
    change (Fin s.count → Bool) × ScreeningLocationHistory ss at b
    let U' := U.advanceFixedPattern m hm s b.1
    let V' := V.advanceFixedPattern m hm s b.1
    have h₁ := ih b.2 U' V'
    have h₂ : U'.value (ω,z) - U.value (ω,z) = V'.value (η,z) - V.value (η,z) := by
      change U.value (ω,z) - addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre
        (s.forcedMarks b.1) (screeningEnergy m hm s.radius U ω) z - U.value (ω,z) =
        V.value (η,z) - addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre
          (s.forcedMarks b.1) (screeningEnergy m hm s.radius V η) z - V.value (η,z)
      rw [s.addScreeningPotential_forced_eq b.1 (screeningEnergy m hm s.radius U ω)
        (screeningEnergy m hm s.radius V η)]
      ring
    change (physicalScreeningPath m hm U' (screeningLocationHistorySteps ss b.2)).value (ω,z) - U.value (ω,z) =
      (physicalScreeningPath m hm V' (screeningLocationHistorySteps ss b.2)).value (η,z) - V.value (η,z)
    linarith only [h₁, h₂]

/-- Record decisions using the actual pre-stage potential after the
preceding fixed decisions. -/
def realizedScreeningLocationHistory (m : ℝ) (hm : 0 < m) (ω : Ω) :
    (ss : List ScreeningLocationStage) → ScreeningPotentialSection Ω →
    ScreeningLocationMarks ss → ScreeningLocationHistory ss
  | [], _, _ => ()
  | s :: ss, U, u =>
      let b := s.activePattern m hm U ω u.1
      (b, realizedScreeningLocationHistory m hm ω ss (U.advanceFixedPattern m hm s b) u.2)

private theorem screeningPotentialSection_operator_eq_of_pointwise
    (U V : ScreeningPotentialSection Ω) (ω : Ω) (h : ∀ z, U.value (ω,z) = V.value (ω,z)) :
    U.operator ω = V.operator ω := by
  ext f : 1
  apply Lp.ext
  filter_upwards [U.operator_coe ω f, V.operator_coe ω f] with z hU hV
  rw [hU, hV, h z]

/-- The original marks and the realized finite history give the same
actual final screened potential, at the same sample. -/
theorem screeningLocationMarkedSteps_value_eq_realizedHistory
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage)
    (U V : ScreeningPotentialSection Ω) (ω : Ω) (u : ScreeningLocationMarks ss)
    (hUV : ∀ z, U.value (ω,z) = V.value (ω,z)) (x : UnitTorus) :
    (physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).value (ω,x) =
      (physicalScreeningPath m hm V (screeningLocationHistorySteps ss
        (realizedScreeningLocationHistory m hm ω ss V u))).value (ω,x) := by
  induction ss generalizing U V with
  | nil => exact hUV x
  | cons s ss ih =>
    change (Fin s.count → ℝ) × ScreeningLocationMarks ss at u
    let b := s.activePattern m hm V ω u.1
    let U' := U.advance m hm s.radius (fun _ ↦ s.marked u.1) measurable_const
    let V' := V.advanceFixedPattern m hm s b
    have hEq : U.operator ω = V.operator ω := screeningPotentialSection_operator_eq_of_pointwise U V ω hUV
    have hEnergy : screeningEnergy m hm s.radius U ω = screeningEnergy m hm s.radius V ω := by
      unfold screeningEnergy
      rw [hEq]
    have hNew (z : UnitTorus) : U'.value (ω,z) = V'.value (ω,z) := by
      change U.value (ω,z) - addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre
        u.1 (screeningEnergy m hm s.radius U ω) z =
        V.value (ω,z) - addScreeningPotential s.radius.radius s.radius.width s.radius.delta s.centre
          (s.forcedMarks b) (screeningEnergy m hm s.radius V ω) z
      rw [hUV z, hEnergy]
      exact congrArg (V.value (ω,z) - ·) (s.physicalScreeningIncrement_eq_activePattern m hm V ω u.1 z)
    exact ih U' V' u.2 hNew

def ScreeningLocationStage.activationWeight (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ω : Ω)
    (b : Fin s.count → Bool) : ℝ :=
  ∏ i : Fin s.count,
    let p := activationProbability s.radius.delta (screeningEnergy m hm s.radius U ω (s.centre i))
    if b i then p else 1 - p

private def markInterval (p : ℝ) (b : Bool) : Set ℝ := if b then Iic p else Ioi p

private theorem mem_markInterval_iff (p u : ℝ) (b : Bool) :
    u ∈ markInterval p b ↔ decide (u ≤ p) = b := by
  cases b <;> simp [markInterval, not_le]

private theorem measurableSet_markInterval (p : ℝ) (b : Bool) : MeasurableSet (markInterval p b) := by
  cases b
  · exact measurableSet_Ioi
  · exact measurableSet_Iic

private theorem uniformMark_markInterval (p : ℝ) (b : Bool) (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    ActivationDecisionTree.uniformMark (markInterval p b) = ENNReal.ofReal (if b then p else 1 - p) := by
  rw [ActivationDecisionTree.uniformMark, Measure.restrict_apply' measurableSet_Icc]
  cases b with
  | false =>
    change volume (Ioi p ∩ Icc 0 1) = _
    have hSet : Ioi p ∩ Icc 0 1 = Ioc p 1 := by
      ext u
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hp.trans h.1.le, h.2⟩⟩
    simp [hSet, Real.volume_Ioc]
  | true =>
    change volume (Iic p ∩ Icc 0 1) = _
    have hSet : Iic p ∩ Icc 0 1 = Icc 0 p := by
      ext u
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h₁⟩⟩
    simp [hSet, Real.volume_Icc]

theorem ScreeningLocationStage.activationWeight_nonneg (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ω : Ω) (b : Fin s.count → Bool) :
    0 ≤ s.activationWeight m hm U ω b := by
  unfold ScreeningLocationStage.activationWeight
  apply Finset.prod_nonneg
  intro i _
  cases h : b i
  · exact sub_nonneg.mpr (activationProfile_le_one _)
  · exact activationProfile_nonneg _

private theorem stagePatternFiber_eq_pi (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ω : Ω) (b : Fin s.count → Bool) :
    {u : Fin s.count → ℝ | s.activePattern m hm U ω u = b} = Set.pi Set.univ
      (fun i ↦ markInterval (activationProbability s.radius.delta (screeningEnergy m hm s.radius U ω (s.centre i))) (b i)) := by
  ext u
  simp only [Set.mem_setOf, Set.mem_pi, Set.mem_univ, forall_true_left, mem_markInterval_iff]
  exact ⟨fun h i ↦ congrFun h i, funext⟩

theorem measurableSet_stagePatternFiber (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ω : Ω) (b : Fin s.count → Bool) :
    MeasurableSet {u : Fin s.count → ℝ | s.activePattern m hm U ω u = b} := by
  rw [stagePatternFiber_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_markInterval _ _

theorem measure_stagePatternFiber (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω) (ω : Ω) (b : Fin s.count → Bool) :
    (Measure.pi (fun _ : Fin s.count ↦ ActivationDecisionTree.uniformMark))
      {u : Fin s.count → ℝ | s.activePattern m hm U ω u = b} = ENNReal.ofReal (s.activationWeight m hm U ω b) := by
  rw [stagePatternFiber_eq_pi, Measure.pi_pi, ScreeningLocationStage.activationWeight,
    ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    exact uniformMark_markInterval _ _ (activationProfile_nonneg _) (activationProfile_le_one _)
  · intro i _
    cases h : b i
    · exact sub_nonneg.mpr (activationProfile_le_one _)
    · exact activationProfile_nonneg _

/-- History weight is a product of the actual pre-stage probabilities.
Each successive factor is computed after the preceding fixed choices. -/
def screeningLocationHistoryWeight (m : ℝ) (hm : 0 < m) (ω : Ω) :
    (ss : List ScreeningLocationStage) → ScreeningPotentialSection Ω → ScreeningLocationHistory ss → ℝ
  | [], _, _ => 1
  | s :: ss, U, b => s.activationWeight m hm U ω b.1 *
      screeningLocationHistoryWeight m hm ω ss (U.advanceFixedPattern m hm s b.1) b.2

theorem screeningLocationHistoryWeight_nonneg (m : ℝ) (hm : 0 < m) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss) :
    0 ≤ screeningLocationHistoryWeight m hm ω ss U b := by
  induction ss generalizing U with
  | nil => exact zero_le_one
  | cons s ss ih => exact mul_nonneg (s.activationWeight_nonneg m hm U ω b.1) (ih _ b.2)

private theorem screeningLocationHistoryFiber_cons (m : ℝ) (hm : 0 < m) (ω : Ω)
    (s : ScreeningLocationStage) (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω)
    (b : ScreeningLocationHistory (s :: ss)) :
    {u : ScreeningLocationMarks (s :: ss) | realizedScreeningLocationHistory m hm ω (s :: ss) U u = b} =
      {u : Fin s.count → ℝ | s.activePattern m hm U ω u = b.1} ×ˢ
        {u : ScreeningLocationMarks ss | realizedScreeningLocationHistory m hm ω ss
          (U.advanceFixedPattern m hm s b.1) u = b.2} := by
  ext u
  change ((s.activePattern m hm U ω u.1,
    realizedScreeningLocationHistory m hm ω ss (U.advanceFixedPattern m hm s (s.activePattern m hm U ω u.1)) u.2) = b) ↔
    (s.activePattern m hm U ω u.1 = b.1 ∧
      realizedScreeningLocationHistory m hm ω ss (U.advanceFixedPattern m hm s b.1) u.2 = b.2)
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    change s.activePattern m hm U ω u.1 = b.1 at h₁
    have h₂ := congrArg Prod.snd h
    exact ⟨h₁, by simpa only [h₁] using h₂⟩
  · rintro ⟨h₁, h₂⟩
    apply Prod.ext h₁
    simpa only [h₁] using h₂

theorem measurableSet_screeningLocationHistoryFiber (m : ℝ) (hm : 0 < m) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss) :
    MeasurableSet {u : ScreeningLocationMarks ss | realizedScreeningLocationHistory m hm ω ss U u = b} := by
  induction ss generalizing U with
  | nil =>
    change Unit at b
    cases b
    simp [realizedScreeningLocationHistory]
  | cons s ss ih =>
    rw [screeningLocationHistoryFiber_cons]
    exact (measurableSet_stagePatternFiber s m hm U ω b.1).prod (ih _ b.2)

/-- Conditional on the fixed candidate locations, the literal complete
history has exactly the product weight of its activation decisions. -/
theorem measure_screeningLocationHistoryFiber (m : ℝ) (hm : 0 < m) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss) :
    screeningLocationMarksMeasure ss {u : ScreeningLocationMarks ss |
      realizedScreeningLocationHistory m hm ω ss U u = b} =
      ENNReal.ofReal (screeningLocationHistoryWeight m hm ω ss U b) := by
  induction ss generalizing U with
  | nil =>
    change Unit at b
    cases b
    simp [screeningLocationMarksMeasure, realizedScreeningLocationHistory, screeningLocationHistoryWeight]
  | cons s ss ih =>
    rw [screeningLocationHistoryFiber_cons]
    change ((Measure.pi (fun _ : Fin s.count ↦ ActivationDecisionTree.uniformMark)).prod
      (screeningLocationMarksMeasure ss)) (_ ×ˢ _) = _
    rw [Measure.prod_prod, measure_stagePatternFiber, ih _ b.2, screeningLocationHistoryWeight,
      ENNReal.ofReal_mul (s.activationWeight_nonneg m hm U ω b.1)]

/-- Integrating any real observable of the realized history is the
finite sum against its actual conditional history weights. -/
theorem integral_realizedScreeningLocationHistory (m : ℝ) (hm : 0 < m) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (F : ScreeningLocationHistory ss → ℝ) :
    (∫ u, F (realizedScreeningLocationHistory m hm ω ss U u) ∂screeningLocationMarksMeasure ss) =
      ∑ b, screeningLocationHistoryWeight m hm ω ss U b * F b := by
  letI : MeasurableSpace (ScreeningLocationHistory ss) := ⊤
  letI : MeasurableSingletonClass (ScreeningLocationHistory ss) := ⟨fun _ ↦ trivial⟩
  let draw := realizedScreeningLocationHistory m hm ω ss U
  let μ := (screeningLocationMarksMeasure ss).map draw
  have hD : Measurable draw := measurable_to_countable' fun b ↦ measurableSet_screeningLocationHistoryFiber m hm ω ss U b
  have hF : Measurable F := measurable_of_finite F
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map hD.aemeasurable
  rw [← integral_map hD.aemeasurable hF.aestronglyMeasurable]
  change (∫ b, F b ∂μ) = _
  rw [integral_fintype F Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro b _
  rw [Measure.real_def, Measure.map_apply hD (measurableSet_singleton b)]
  change ((screeningLocationMarksMeasure ss {u | realizedScreeningLocationHistory m hm ω ss U u = b}).toReal) * F b = _
  rw [measure_screeningLocationHistoryFiber, ENNReal.toReal_ofReal (screeningLocationHistoryWeight_nonneg m hm ω ss U b)]

def unitZeroScreeningPotential : ScreeningPotentialSection Unit :=
  ⟨fun _ ↦ 0, measurable_const, 0, le_rfl, fun _ ↦ abs_zero.le⟩

/-- The operator of the frozen correction, evaluated with zero input. -/
def screeningLocationHistoryCorrection (m : ℝ) (hm : 0 < m)
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) : UnitTorusOperator :=
  (physicalScreeningPath m hm unitZeroScreeningPotential (screeningLocationHistorySteps ss b)).operator ()

theorem screeningLocationHistoryCorrection_inner_symmetric (m : ℝ) (hm : 0 < m)
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss) (f k : UnitTorusL2) :
    ⟪screeningLocationHistoryCorrection m hm ss b f, k⟫_ℂ =
      ⟪f, screeningLocationHistoryCorrection m hm ss b k⟫_ℂ :=
  (physicalScreeningPath m hm unitZeroScreeningPotential (screeningLocationHistorySteps ss b)).operator_inner_symmetric () f k

/-- The operator with fixed decisions is precisely the initial operator
plus a deterministic correction. -/
theorem screeningLocationHistorySteps_operator_eq_add (m : ℝ) (hm : 0 < m)
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss)
    (U : ScreeningPotentialSection Ω) (ω : Ω) :
    (physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)).operator ω =
      U.operator ω + screeningLocationHistoryCorrection m hm ss b := by
  let V := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
  let A := physicalScreeningPath m hm unitZeroScreeningPotential (screeningLocationHistorySteps ss b)
  ext f : 1
  apply Lp.ext
  change ⇑(V.operator ω f) =ᵐ[(volume : Measure UnitTorus)] ⇑(U.operator ω f + A.operator () f)
  filter_upwards [V.operator_coe ω f, U.operator_coe ω f, A.operator_coe () f,
    Lp.coeFn_add (U.operator ω f) (A.operator () f)] with z hV hU hA hAdd
  have hVal : V.value (ω,z) = U.value (ω,z) + A.value ((),z) := by
    have h := screeningLocationHistorySteps_value_sub_initial_eq m hm ss b U unitZeroScreeningPotential ω () z
    change V.value (ω,z) - U.value (ω,z) = A.value ((),z) - 0 at h
    linarith
  rw [hV, hAdd, Pi.add_apply, hU, hA, hVal, Complex.ofReal_add, add_mul]

theorem screeningLocationMarkedSteps_operator_eq_realizedHistory
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage)
    (U : ScreeningPotentialSection Ω) (ω : Ω) (u : ScreeningLocationMarks ss) :
    (physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator ω =
      (physicalScreeningPath m hm U (screeningLocationHistorySteps ss
        (realizedScreeningLocationHistory m hm ω ss U u))).operator ω := by
  apply screeningPotentialSection_operator_eq_of_pointwise
  exact screeningLocationMarkedSteps_value_eq_realizedHistory m hm ss U U ω u (fun _ ↦ rfl)

theorem sum_screeningLocationHistoryWeight (m : ℝ) (hm : 0 < m) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) :
    (∑ b, screeningLocationHistoryWeight m hm ω ss U b) = 1 := by
  simpa only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, mul_one] using
    (integral_realizedScreeningLocationHistory m hm ω ss U (fun _ ↦ 1)).symm

theorem screeningLocationHistoryWeight_le_one (m : ℝ) (hm : 0 < m) (ω : Ω)
    (ss : List ScreeningLocationStage) (U : ScreeningPotentialSection Ω) (b : ScreeningLocationHistory ss) :
    screeningLocationHistoryWeight m hm ω ss U b ≤ 1 := by
  rw [← sum_screeningLocationHistoryWeight m hm ω ss U]
  exact Finset.single_le_sum (fun p _ ↦ screeningLocationHistoryWeight_nonneg m hm ω ss U p) (Finset.mem_univ b)

end
end FixedMass
