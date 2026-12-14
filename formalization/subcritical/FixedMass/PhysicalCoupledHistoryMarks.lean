import FixedMass.PhysicalCoupledStageMarks

/-! Conditional joint law of the two physical histories, constructed by
sequentially drawing the private and common marks of each stage. -/

open Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledHistoryMarks_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

def History : List PhysicalCoupledLocationStage → Type
  | [] => Unit
  | s::ss => s.Pattern × History ss

instance historyFintype : (ss : List PhysicalCoupledLocationStage) → Fintype (History ss)
  | [] => inferInstanceAs (Fintype Unit)
  | s::ss =>
      letI := historyFintype ss
      inferInstanceAs (Fintype (s.Pattern × History ss))

def HistoryMarks : List PhysicalCoupledLocationStage → Type
  | [] => Unit
  | s::ss => s.Marks × HistoryMarks ss

instance historyMarksMeasurableSpace : (ss : List PhysicalCoupledLocationStage) → MeasurableSpace (HistoryMarks ss)
  | [] => inferInstanceAs (MeasurableSpace Unit)
  | s::ss =>
      letI := historyMarksMeasurableSpace ss
      inferInstanceAs (MeasurableSpace (s.Marks × HistoryMarks ss))

def historyMarkLaw : (ss : List PhysicalCoupledLocationStage) → Measure (HistoryMarks ss)
  | [] => Measure.dirac ()
  | s::ss => s.markLaw.prod (historyMarkLaw ss)

instance historyMarkLaw_probability : (ss : List PhysicalCoupledLocationStage) →
    IsProbabilityMeasure (historyMarkLaw ss)
  | [] => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | s::ss =>
      letI := historyMarkLaw_probability ss
      inferInstanceAs (IsProbabilityMeasure (s.markLaw.prod (historyMarkLaw ss)))

def leftHistory : (ss : List PhysicalCoupledLocationStage) → History ss →
    ScreeningLocationHistory (ss.map PhysicalCoupledLocationStage.left)
  | [],_ => ()
  | _::ss,b => (Fin.addCases b.1.1.1 b.1.2,leftHistory ss b.2)

def rightHistory : (ss : List PhysicalCoupledLocationStage) → History ss →
    ScreeningLocationHistory (ss.map PhysicalCoupledLocationStage.right)
  | [],_ => ()
  | _::ss,b => (Fin.addCases b.1.1.2 b.1.2,rightHistory ss b.2)

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

def realizedHistory (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) :
    (ss : List PhysicalCoupledLocationStage) →
    ScreeningPotentialSection Ω → ScreeningPotentialSection Ξ → HistoryMarks ss → History ss
  | [],_,_,_ => ()
  | s::ss,U,V,u =>
      let b := s.pattern m hm U V p q u.1
      (b,realizedHistory m hm p q ss
        (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2))
        (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2)) u.2)

def historyWeight (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) :
    (ss : List PhysicalCoupledLocationStage) →
    ScreeningPotentialSection Ω → ScreeningPotentialSection Ξ → History ss → ℝ
  | [],_,_,_ => 1
  | s::ss,U,V,b =>
      s.weight m hm U V p q b.1 * historyWeight m hm p q ss
        (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1.1 b.1.2))
        (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.1.2 b.1.2)) b.2

theorem historyWeight_nonneg (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (b : History ss) :
    0 ≤ historyWeight m hm p q ss U V b := by
  induction ss generalizing U V with
  | nil => exact zero_le_one
  | cons s ss ih =>
      rw [historyWeight]
      apply mul_nonneg _ (ih _ _ b.2)
      exact mul_nonneg (mul_nonneg (s.leftPrivate.activationWeight_nonneg m hm U p b.1.1.1)
        (s.rightPrivate.activationWeight_nonneg m hm V q b.1.1.2))
        (s.common.activationWeight_nonneg m hm U p b.1.2)

theorem realizedHistoryFiber_cons (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (s : PhysicalCoupledLocationStage) (ss : List PhysicalCoupledLocationStage)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (b : History (s::ss)) :
    {u : HistoryMarks (s::ss) | realizedHistory m hm p q (s::ss) U V u = b} =
      {u | s.pattern m hm U V p q u = b.1} ×ˢ
        {u | realizedHistory m hm p q ss
          (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1.1 b.1.2))
          (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.1.2 b.1.2)) u = b.2} := by
  ext u
  rcases b with ⟨b₀,b₁⟩
  change (s.pattern m hm U V p q u.1,_) = (b₀,b₁) ↔ _
  simp only [Prod.mk.injEq,mem_prod,mem_setOf_eq]
  constructor
  · rintro ⟨h₀,h₁⟩
    have h : s.pattern m hm U V p q u.1 = b₀ := h₀
    rw [h] at h₁
    exact ⟨h,h₁⟩
  · rintro ⟨h₀,h₁⟩
    have h : s.pattern m hm U V p q u.1 = b₀ := h₀
    exact ⟨h,by rw [h]; exact h₁⟩

theorem measure_realizedHistoryFiber (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (b : History ss) :
    historyMarkLaw ss {u | realizedHistory m hm p q ss U V u = b} =
      ENNReal.ofReal (historyWeight m hm p q ss U V b) := by
  induction ss generalizing U V with
  | nil =>
      have h : {u : HistoryMarks [] | realizedHistory m hm p q [] U V u = b} = univ := by
        ext u
        simp only [realizedHistory,mem_setOf_eq,mem_univ,iff_true]
        change () = (b : Unit)
        exact Subsingleton.elim _ _
      rw [h,measure_univ,historyWeight,ENNReal.ofReal_one]
  | cons s ss ih =>
      rw [realizedHistoryFiber_cons,historyMarkLaw]
      let S : Set s.Marks := {u | s.pattern m hm U V p q u = b.1}
      let T : Set (HistoryMarks ss) := {u | realizedHistory m hm p q ss
        (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1.1 b.1.2))
        (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.1.2 b.1.2)) u = b.2}
      have hProd : (s.markLaw.prod (historyMarkLaw ss)) (S ×ˢ T) =
          s.markLaw S * historyMarkLaw ss T := Measure.prod_prod S T
      refine hProd.trans ?_
      have hS : s.markLaw S = ENNReal.ofReal (s.weight m hm U V p q b.1) :=
        s.measure_pattern_fiber m hm U V p q b.1
      have hT : historyMarkLaw ss T = ENNReal.ofReal (historyWeight m hm p q ss
          (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1.1 b.1.2))
          (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.1.2 b.1.2)) b.2) :=
        ih _ _ b.2
      rw [hS,hT,historyWeight]
      exact (ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (s.leftPrivate.activationWeight_nonneg m hm U p b.1.1.1)
          (s.rightPrivate.activationWeight_nonneg m hm V q b.1.1.2))
        (s.common.activationWeight_nonneg m hm U p b.1.2))).symm

theorem measurableSet_realizedHistoryFiber (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (b : History ss) :
    MeasurableSet {u | realizedHistory m hm p q ss U V u = b} := by
  induction ss generalizing U V with
  | nil =>
      change Unit at b
      cases b
      simp [realizedHistory]
  | cons s ss ih =>
      rw [realizedHistoryFiber_cons]
      exact (s.measurableSet_pattern_fiber m hm U V p q b.1).prod (ih _ _ b.2)

/-- Exact conditional expectation under the grouped fresh-mark law. -/
theorem integral_realizedHistory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (F : History ss → E) :
    (∫ u, F (realizedHistory m hm p q ss U V u) ∂historyMarkLaw ss) =
      ∑ b : History ss, historyWeight m hm p q ss U V b • F b := by
  letI : MeasurableSpace (History ss) := ⊤
  letI : MeasurableSingletonClass (History ss) := ⟨fun _ ↦ trivial⟩
  let draw := realizedHistory m hm p q ss U V
  let μ := (historyMarkLaw ss).map draw
  have hD : Measurable draw := measurable_to_countable' fun b ↦ measurableSet_realizedHistoryFiber m hm p q ss U V b
  have hF : Measurable F := measurable_of_finite F
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map hD.aemeasurable
  rw [← integral_map hD.aemeasurable hF.aestronglyMeasurable]
  change (∫ b, F b ∂μ) = _
  rw [integral_fintype F Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro b _
  rw [Measure.real_def,Measure.map_apply hD (measurableSet_singleton b)]
  change ((historyMarkLaw ss {u | realizedHistory m hm p q ss U V u = b}).toReal) • F b = _
  rw [measure_realizedHistoryFiber,ENNReal.toReal_ofReal (historyWeight_nonneg m hm p q ss U V b)]

/-- Every private mark is kept in the current enlargement, and the
common marks are strictly outside it. -/
def LocationCondition (z : UnitTorus) : List PhysicalCoupledLocationStage → ℝ → Prop
  | [],_ => True
  | s::ss,R =>
      let S := R+max 0 (s.radius.width/2)
      (∀ i, dist (s.leftCentre i) z ≤ S) ∧ (∀ i, dist (s.rightCentre i) z ≤ S) ∧
      (∀ i, S < dist (s.commonCentre i) z) ∧ LocationCondition z ss (S+s.radius.inputReach)

def SharedInputs (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) :
    List PhysicalCoupledLocationStage → ScreeningPotentialSection Ω → ScreeningPotentialSection Ξ → Prop
  | [],_,_ => True
  | s::ss,U,V =>
      (∀ i, screeningEnergy m hm s.radius U p (s.commonCentre i) =
        screeningEnergy m hm s.radius V q (s.commonCentre i)) ∧
      ∀ b : s.Pattern, SharedInputs m hm p q ss
        (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2))
        (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2))

theorem sharedInputs_of_locations (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ) (z : UnitTorus)
    (ss : List PhysicalCoupledLocationStage) (R : ℝ)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hLoc : LocationCondition z ss R)
    (hU : ∀ x : UnitTorus, R < dist x z → U.value (p,x) = V.value (q,x)) :
    SharedInputs m hm p q ss U V := by
  induction ss generalizing R U V with
  | nil => trivial
  | cons s ss ih =>
      let S := R+max 0 (s.radius.width/2)
      have hR : R ≤ S := le_add_of_nonneg_right (le_max_left _ _)
      have hR' : R+s.radius.width/2 ≤ S := add_le_add_left (le_max_right _ _) _
      refine ⟨s.common_energy_eq_of_agree_outside m hm U V p q z R hU (fun i ↦
        hR'.trans_lt (hLoc.2.2.1 i)),?_⟩
      intro b
      exact ih (S+s.radius.inputReach) _ _ hLoc.2.2.2
        (s.advanceForced_eq_outside m hm U V p q b z S hLoc.1 hLoc.2.1
          (fun x hx ↦ hU x (hR.trans_lt hx)))

set_option maxHeartbeats 850000 in
theorem sum_historyWeight_mul_left (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (F : ScreeningLocationHistory (ss.map left) → ℝ) :
    (∑ b : History ss, historyWeight m hm p q ss U V b*F (leftHistory ss b)) =
      ∑ b : ScreeningLocationHistory (ss.map left),
        screeningLocationHistoryWeight m hm p (ss.map left) U b*F b := by
  induction ss generalizing U V with
  | nil => simp [historyWeight,leftHistory,screeningLocationHistoryWeight,History,historyFintype,
      ScreeningLocationHistory,screeningLocationHistoryFintype]
  | cons s ss ih =>
      let U' (b : Fin s.left.count → Bool) := U.advanceFixedPattern m hm s.left b
      let V' (b : Fin s.right.count → Bool) := V.advanceFixedPattern m hm s.right b
      let H (b : Fin s.left.count → Bool) :=
        ∑ p' : ScreeningLocationHistory (ss.map left),
          screeningLocationHistoryWeight m hm p (ss.map left) (U' b) p'*F (b,p')
      calc
        _ = ∑ b : s.Pattern, ∑ w : History ss,
          historyWeight m hm p q (s::ss) U V (b,w)*F (leftHistory (s::ss) (b,w)) := Fintype.sum_prod_type _
        _ = ∑ b : s.Pattern, s.weight m hm U V p q b*H (Fin.addCases b.1.1 b.2) := by
          apply Finset.sum_congr rfl
          intro b _
          let bₗ : Fin s.left.count → Bool := Fin.addCases b.1.1 b.2
          let bᵣ : Fin s.right.count → Bool := Fin.addCases b.1.2 b.2
          change (∑ w : History ss, (s.weight m hm U V p q b *
            historyWeight m hm p q ss (U' bₗ) (V' bᵣ) w)*F (bₗ,leftHistory ss w)) =
              s.weight m hm U V p q b*H bₗ
          simp_rw [mul_assoc,← Finset.mul_sum]
          rw [ih (U' bₗ) (V' bᵣ) (fun u ↦ F (bₗ,u))]
        _ = ∑ b : Fin s.left.count → Bool, s.left.activationWeight m hm U p b*H b :=
          s.sum_weight_mul_left m hm U V p q H
        _ = _ := by
          refine (Eq.trans ?_ (Fintype.sum_prod_type _).symm)
          apply Finset.sum_congr rfl
          intro b _
          simp only [H,Finset.mul_sum,← mul_assoc]
          rfl

set_option maxHeartbeats 850000 in
theorem sum_historyWeight_mul_right (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (hS : SharedInputs m hm p q ss U V)
    (F : ScreeningLocationHistory (ss.map right) → ℝ) :
    (∑ b : History ss, historyWeight m hm p q ss U V b*F (rightHistory ss b)) =
      ∑ b : ScreeningLocationHistory (ss.map right),
        screeningLocationHistoryWeight m hm q (ss.map right) V b*F b := by
  induction ss generalizing U V with
  | nil => simp [historyWeight,rightHistory,screeningLocationHistoryWeight,History,historyFintype,
      ScreeningLocationHistory,screeningLocationHistoryFintype]
  | cons s ss ih =>
      let U' (b : Fin s.left.count → Bool) := U.advanceFixedPattern m hm s.left b
      let V' (b : Fin s.right.count → Bool) := V.advanceFixedPattern m hm s.right b
      let H (b : Fin s.right.count → Bool) :=
        ∑ q' : ScreeningLocationHistory (ss.map right),
          screeningLocationHistoryWeight m hm q (ss.map right) (V' b) q'*F (b,q')
      calc
        _ = ∑ b : s.Pattern, ∑ w : History ss,
          historyWeight m hm p q (s::ss) U V (b,w)*F (rightHistory (s::ss) (b,w)) := Fintype.sum_prod_type _
        _ = ∑ b : s.Pattern, s.weight m hm U V p q b*H (Fin.addCases b.1.2 b.2) := by
          apply Finset.sum_congr rfl
          intro b _
          let bₗ : Fin s.left.count → Bool := Fin.addCases b.1.1 b.2
          let bᵣ : Fin s.right.count → Bool := Fin.addCases b.1.2 b.2
          change (∑ w : History ss, (s.weight m hm U V p q b *
            historyWeight m hm p q ss (U' bₗ) (V' bᵣ) w)*F (bᵣ,rightHistory ss w)) =
              s.weight m hm U V p q b*H bᵣ
          simp_rw [mul_assoc,← Finset.mul_sum]
          rw [ih (U' bₗ) (V' bᵣ) (hS.2 b) (fun u ↦ F (bᵣ,u))]
        _ = ∑ b : Fin s.right.count → Bool, s.right.activationWeight m hm V q b*H b :=
          s.sum_weight_mul_right m hm U V p q H hS.1
        _ = _ := by
          refine (Eq.trans ?_ (Fintype.sum_prod_type _).symm)
          apply Finset.sum_congr rfl
          intro b _
          simp only [H,Finset.mul_sum,← mul_assoc]
          rfl

theorem sum_historyWeight_two_tails_le (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (hS : SharedInputs m hm p q ss U V)
    (G : History ss → ℝ) (F : ScreeningLocationHistory (ss.map left) → ℝ)
    (H : ScreeningLocationHistory (ss.map right) → ℝ)
    (hBound : ∀ b, G b ≤ F (leftHistory ss b)+H (rightHistory ss b)) (a b : ℝ) :
    (∑ w : History ss, historyWeight m hm p q ss U V w*(if a+b < G w then 1 else 0)) ≤
      (∑ w : ScreeningLocationHistory (ss.map left), screeningLocationHistoryWeight m hm p (ss.map left) U w*
        (if a < F w then 1 else 0)) +
      (∑ w : ScreeningLocationHistory (ss.map right), screeningLocationHistoryWeight m hm q (ss.map right) V w*
        (if b < H w then 1 else 0)) := by
  let F' (w : ScreeningLocationHistory (ss.map left)) : ℝ := if a < F w then 1 else 0
  let H' (w : ScreeningLocationHistory (ss.map right)) : ℝ := if b < H w then 1 else 0
  have hPoint (w : History ss) :
      (if a+b < G w then (1 : ℝ) else 0) ≤ F' (leftHistory ss w)+H' (rightHistory ss w) := by
    by_cases hw : a+b < G w
    · have hEither : a < F (leftHistory ss w) ∨ b < H (rightHistory ss w) := by
        by_contra! h
        exact (not_le_of_gt hw) ((hBound w).trans (add_le_add h.1 h.2))
      rcases hEither with h | h <;> simp only [if_pos hw,F',H',if_pos h] <;> split <;> norm_num
    · simp only [if_neg hw,F',H']
      split <;> split <;> norm_num
  calc
    _ ≤ ∑ w : History ss, historyWeight m hm p q ss U V w*
        (F' (leftHistory ss w)+H' (rightHistory ss w)) :=
      Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hPoint w) (historyWeight_nonneg m hm p q ss U V w)
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib]
      rw [sum_historyWeight_mul_left m hm p q ss U V F',sum_historyWeight_mul_right m hm p q ss U V hS H']

theorem historyWeight_le_leftHistoryWeight (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (b : History ss) :
    historyWeight m hm p q ss U V b ≤
      screeningLocationHistoryWeight m hm p (ss.map left) U (leftHistory ss b) := by
  classical
  let F (u : ScreeningLocationHistory (ss.map left)) : ℝ := if u = leftHistory ss b then 1 else 0
  have h (u : History ss) : 0 ≤ historyWeight m hm p q ss U V u*F (leftHistory ss u) :=
    mul_nonneg (historyWeight_nonneg m hm p q ss U V u) (by unfold F; split <;> norm_num)
  calc
    _ = historyWeight m hm p q ss U V b*F (leftHistory ss b) := by simp [F]
    _ ≤ ∑ u : History ss, historyWeight m hm p q ss U V u*F (leftHistory ss u) :=
      Finset.single_le_sum (fun u _ ↦ h u) (Finset.mem_univ b)
    _ = _ := by
      rw [sum_historyWeight_mul_left m hm p q ss U V F]
      simp [F]

theorem historyWeight_le_rightHistoryWeight (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (U : ScreeningPotentialSection Ω)
    (V : ScreeningPotentialSection Ξ) (hS : SharedInputs m hm p q ss U V) (b : History ss) :
    historyWeight m hm p q ss U V b ≤
      screeningLocationHistoryWeight m hm q (ss.map right) V (rightHistory ss b) := by
  classical
  let F (u : ScreeningLocationHistory (ss.map right)) : ℝ := if u = rightHistory ss b then 1 else 0
  have h (u : History ss) : 0 ≤ historyWeight m hm p q ss U V u*F (rightHistory ss u) :=
    mul_nonneg (historyWeight_nonneg m hm p q ss U V u) (by unfold F; split <;> norm_num)
  calc
    _ = historyWeight m hm p q ss U V b*F (rightHistory ss b) := by simp [F]
    _ ≤ ∑ u : History ss, historyWeight m hm p q ss U V u*F (rightHistory ss u) :=
      Finset.single_le_sum (fun u _ ↦ h u) (Finset.mem_univ b)
    _ = _ := by
      rw [sum_historyWeight_mul_right m hm p q ss U V hS F]
      simp [F]

end PhysicalCoupledLocationStage
end FixedMass
