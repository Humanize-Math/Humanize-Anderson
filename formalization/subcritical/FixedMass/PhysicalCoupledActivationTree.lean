import FixedMass.ActivationDecisionBatch
import FixedMass.PhysicalCoupledHistoryMarks
import FixedMass.PhysicalLocalizedActivationScore

/-! The finite physical two-copy weight has one decision per fresh
mark, including one for each common exterior candidate. -/

open Filter Function MeasureTheory Metric PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledActivationTree_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

def batchSize (s : PhysicalCoupledLocationStage) : ℕ := s.leftCount+(s.rightCount+s.commonCount)

def patternEquivBatch (s : PhysicalCoupledLocationStage) :
    s.Pattern ≃ (Fin s.batchSize → Bool) :=
  (Equiv.prodAssoc (Fin s.leftCount → Bool) (Fin s.rightCount → Bool) (Fin s.commonCount → Bool)).trans
    (((Equiv.refl (Fin s.leftCount → Bool)).prodCongr (finAppendPatternEquiv s.rightCount s.commonCount)).trans
      (finAppendPatternEquiv s.leftCount (s.rightCount+s.commonCount)))

def activationBatch (s : PhysicalCoupledLocationStage)
    (A L m : ℝ) (hm : 0 < m) (U V : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (z : UnitTorus) (M : ℝ) : Fin s.batchSize → ActivationDecision :=
  Fin.addCases
    (fun i ↦ physicalSpatialActivationDecision A L m hm s.radius U K z (s.leftCentre i) M)
    (Fin.addCases
      (fun i ↦ physicalSpatialActivationDecision A L m hm s.radius V K z (s.rightCentre i) M)
      (fun i ↦ physicalSpatialActivationDecision A L m hm s.radius U K z (s.commonCentre i) M))

theorem prod_activationBatch_factors_eq_weight (s : PhysicalCoupledLocationStage)
    (A L m : ℝ) (hm : 0 < m) (U V : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (z : UnitTorus) (M t : ℝ) (b : s.Pattern) :
    (∏ i : Fin s.batchSize, (s.activationBatch A L m hm U V K z M i).factor t (s.patternEquivBatch b i)) =
      s.weight m hm U V t t b := by
  have hPattern (i : Fin s.batchSize) :
      s.patternEquivBatch b i = Fin.addCases b.1.1 (Fin.addCases b.1.2 b.2) i := rfl
  simp_rw [hPattern]
  change (∏ i : Fin (s.leftCount+(s.rightCount+s.commonCount)), _) = _
  rw [Fin.prod_univ_add,Fin.prod_univ_add]
  simp only [activationBatch,Fin.addCases_left,Fin.addCases_right,weight,
    ScreeningLocationStage.activationWeight,leftPrivate,rightPrivate,common]
  have hFactor (U' : ScreeningPotentialSection ℝ) (x : UnitTorus) (a : Bool) :
      (physicalSpatialActivationDecision A L m hm s.radius U' K z x M).factor t a =
        if a then activationProbability s.radius.delta (screeningEnergy m hm s.radius U' t x)
        else 1-activationProbability s.radius.delta (screeningEnergy m hm s.radius U' t x) := by
    cases a <;> simp only [ActivationDecision.factor,Bool.false_eq_true,if_false,if_true,
      physicalSpatialActivationDecision_probability]
  simp_rw [hFactor]
  ring

def batchHistorySize : List PhysicalCoupledLocationStage → ℕ
  | [] => 0
  | s::ss => batchHistorySize ss+s.batchSize

def historyEquivBatch : (ss : List PhysicalCoupledLocationStage) →
    ActivationDecisionTree.History (batchHistorySize ss) ≃ History ss
  | [] => Equiv.refl _
  | s::ss => (ActivationDecisionTree.batchHistoryEquiv _ _).trans
      (s.patternEquivBatch.symm.prodCongr (historyEquivBatch ss))

def activationHistoryTree (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M : ℝ) :
    (ss : List PhysicalCoupledLocationStage) →
    ScreeningPotentialSection ℝ → ScreeningPotentialSection ℝ →
    ActivationDecisionTree (batchHistorySize ss)
  | [],_,_ => .empty
  | s::ss,U,V =>
      ActivationDecisionTree.prependBatch _ (s.activationBatch A L m hm U V K z M) fun w ↦
        let b := s.patternEquivBatch.symm w
        activationHistoryTree A L m hm K z M ss
          (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2))
          (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2))

theorem activationHistoryTree_weight_eq (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M t : ℝ) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (h : ActivationDecisionTree.History (batchHistorySize ss)) :
    (activationHistoryTree A L m hm K z M ss U V).weight t h =
      historyWeight m hm t t ss U V (historyEquivBatch ss h) := by
  induction ss generalizing U V with
  | nil => rfl
  | cons s ss ih =>
      let a := ActivationDecisionTree.splitBatchHistory s.batchSize h
      let b := s.patternEquivBatch.symm a.1
      let U' := U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2)
      let V' := V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2)
      unfold activationHistoryTree
      rw [ActivationDecisionTree.weight_prependBatch]
      change (∏ i : Fin s.batchSize, (s.activationBatch A L m hm U V K z M i).factor t (a.1 i)) *
        (activationHistoryTree A L m hm K z M ss U' V').weight t a.2 =
          s.weight m hm U V t t b*historyWeight m hm t t ss U' V' (historyEquivBatch ss a.2)
      rw [ih U' V' a.2,← s.prod_activationBatch_factors_eq_weight A L m hm U V K z M t b]
      rw [show s.patternEquivBatch b = a.1 from s.patternEquivBatch.apply_symm_apply a.1]

private theorem activationBatch_all (s : PhysicalCoupledLocationStage)
    (A L m : ℝ) (hm : 0 < m) (U V : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (z : UnitTorus) (M : ℝ) (J : ActivationDecision → Prop)
    (hU : ∀ y, J (physicalSpatialActivationDecision A L m hm s.radius U K z y M))
    (hV : ∀ y, J (physicalSpatialActivationDecision A L m hm s.radius V K z y M)) :
    ∀ i, J (s.activationBatch A L m hm U V K z M i) := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [activationBatch,Fin.addCases_left] using hU (s.leftCentre j)
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simpa only [activationBatch,Fin.addCases_right,Fin.addCases_left] using hV (s.rightCentre k)
    · simpa only [activationBatch,Fin.addCases_right] using hU (s.commonCentre k)

private theorem advanceFixedPattern_preserves_steadyOutside
    (U : ScreeningPotentialSection ℝ) (m : ℝ) (hm : 0 < m) (s : ScreeningLocationStage)
    (b : Fin s.count → Bool) (z : UnitTorus) (M : ℝ)
    (hU : ∀ t u : ℝ, ∀ x : UnitTorus, M < dist x z → U.value (t,x) = U.value (u,x)) :
    ∀ t u : ℝ, ∀ x : UnitTorus, M < dist x z →
      (U.advanceFixedPattern m hm s b).value (t,x) = (U.advanceFixedPattern m hm s b).value (u,x) := by
  intro t u x hx
  have h := screeningLocationHistorySteps_value_sub_initial_eq m hm [s] (b,()) U U t u x
  change (U.advanceFixedPattern m hm s b).value (t,x)-U.value (t,x) =
    (U.advanceFixedPattern m hm s b).value (u,x)-U.value (u,x) at h
  linarith only [h,hU t u x hx]

set_option maxHeartbeats 850000 in
theorem ae_hasDerivs_activationHistoryTree (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M : ℝ) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (hU : LipschitzWith K U.operator) (hV : LipschitzWith K V.operator)
    (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (hUloc : ∀ t u : ℝ, ∀ x : UnitTorus, M < dist x z → U.value (t,x) = U.value (u,x))
    (hVloc : ∀ t u : ℝ, ∀ x : UnitTorus, M < dist x z → V.value (t,x) = V.value (u,x)) :
    ∀ᵐ t : ℝ, (activationHistoryTree A L m hm K z M ss U V).HasDerivs t := by
  induction ss generalizing U V with
  | nil => exact ae_of_all _ fun _ ↦ trivial
  | cons s ss ih =>
      let D := s.activationBatch A L m hm U V K z M
      have hδs : 0 < s.radius.delta := hδ s (List.mem_cons_self ..)
      have hNode (i : Fin s.batchSize) :
          ∀ᵐ t : ℝ, HasDerivAt (D i).probability ((D i).probabilityDeriv t) t :=
        s.activationBatch_all A L m hm U V K z M (fun d ↦
          ∀ᵐ t : ℝ, HasDerivAt d.probability (d.probabilityDeriv t) t)
          (fun y ↦ ae_hasDerivAt_physicalSpatialActivationDecision A L m hm s.radius U hδs hU z y M hUloc)
          (fun y ↦ ae_hasDerivAt_physicalSpatialActivationDecision A L m hm s.radius V hδs hV z y M hVloc) i
      let F (a : Fin s.batchSize → Bool) :=
        let b := s.patternEquivBatch.symm a
        activationHistoryTree A L m hm K z M ss
          (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2))
          (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2))
      have hTail (a : Fin s.batchSize → Bool) : ∀ᵐ t : ℝ, (F a).HasDerivs t := by
        let b := s.patternEquivBatch.symm a
        let U' := U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2)
        let V' := V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2)
        exact ih U' V'
          (U.advanceFixedPattern_operator_lipschitzWith m hm s.left _ hU)
          (V.advanceFixedPattern_operator_lipschitzWith m hm s.right _ hV)
          (fun q hq ↦ hδ q (List.mem_cons_of_mem _ hq))
          (advanceFixedPattern_preserves_steadyOutside U m hm s.left _ z M hUloc)
          (advanceFixedPattern_preserves_steadyOutside V m hm s.right _ z M hVloc)
      filter_upwards [ae_all_iff.mpr hNode,ae_all_iff.mpr hTail] with t ht ht'
      exact ActivationDecisionTree.hasDerivs_prependBatch s.batchSize D F t ht ht'

private theorem physicalSpatial_score_nonneg (A L m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) (K : ℝ≥0)
    (z y : UnitTorus) (M t : ℝ) :
    0 ≤ (physicalSpatialActivationDecision A L m hm q U K z y M).relativeScore t := by
  unfold physicalSpatialActivationDecision
  split
  · exact le_rfl
  · exact ActivationDecision.ofRayleigh_score_nonneg A L (physicalActivationScoreConstant q K)
      (physicalActivationScoreRayleigh m hm q U y) (physicalActivationScoreEvent m hm q U y) t

private theorem physicalSpatialActivationDecision_score_at {A L : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hAL : 1 ≤ A*L) (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) {K : ℝ≥0}
    (hU : LipschitzWith K U.operator) (hδ : 0 < q.delta) (z y : UnitTorus) (M t E : ℝ)
    (hE : (physicalActivationScoreConstant q K : ℝ)*(32*Real.exp 2*Real.exp (-(A*L))) ≤ E) :
    let d := physicalSpatialActivationDecision A L m hm q U K z y M
    0 ≤ d.probability t ∧ d.probability t ≤ 1 ∧ 0 ≤ d.relativeScore t ∧
      |d.probabilityDeriv t| ≤ d.relativeScore t*(d.probability t*(1-d.probability t))+E := by
  intro d
  let θ := activationProbability q.delta (screeningEnergy m hm q U t y)
  have hP : d.probability t = θ := physicalSpatialActivationDecision_probability A L m hm q U K z y M t
  have h₀ : 0 ≤ θ := activationProfile_nonneg _
  have h₁ : θ ≤ 1 := activationProfile_le_one _
  refine ⟨hP.symm ▸ h₀,hP.symm ▸ h₁,physicalSpatial_score_nonneg A L m hm q U K z y M t,?_⟩
  exact (abs_physicalSpatialActivationDecision_deriv_le hA hL hAL m hm q U hδ hU z y M t).trans
    (add_le_add_left hE _)

set_option maxHeartbeats 850000 in
theorem activationHistoryTree_scoreBound {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hAL : 1 ≤ A*L) (m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M t E : ℝ) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (hU : LipschitzWith K U.operator) (hV : LipschitzWith K V.operator)
    (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (hE : ∀ s ∈ ss, (physicalActivationScoreConstant s.radius K : ℝ)*
      (32*Real.exp 2*Real.exp (-(A*L))) ≤ E) :
    (activationHistoryTree A L m hm K z M ss U V).ScoreBound (fun _ ↦ E) t := by
  induction ss generalizing U V with
  | nil => trivial
  | cons s ss ih =>
      let D := s.activationBatch A L m hm U V K z M
      have hδs : 0 < s.radius.delta := hδ s (List.mem_cons_self ..)
      have hEs := hE s (List.mem_cons_self ..)
      let J (d : ActivationDecision) :=
        0 ≤ d.probability t ∧ d.probability t ≤ 1 ∧ 0 ≤ d.relativeScore t ∧
        |d.probabilityDeriv t| ≤ d.relativeScore t*(d.probability t*(1-d.probability t))+E
      have hLocal (U' : ScreeningPotentialSection ℝ) (hU' : LipschitzWith K U'.operator) (y : UnitTorus) :
          J (physicalSpatialActivationDecision A L m hm s.radius U' K z y M) :=
        physicalSpatialActivationDecision_score_at hA hL hAL m hm s.radius U' hU' hδs z y M t E hEs
      let F (a : Fin s.batchSize → Bool) :=
        let b := s.patternEquivBatch.symm a
        activationHistoryTree A L m hm K z M ss
          (U.advanceFixedPattern m hm s.left (Fin.addCases b.1.1 b.2))
          (V.advanceFixedPattern m hm s.right (Fin.addCases b.1.2 b.2))
      refine ActivationDecisionTree.scoreBound_prependBatch s.batchSize D F t E
        (s.activationBatch_all A L m hm U V K z M J (hLocal U hU) (hLocal V hV)) fun a ↦ ?_
      let b := s.patternEquivBatch.symm a
      let bₗ : Fin s.left.count → Bool := Fin.addCases b.1.1 b.2
      let bᵣ : Fin s.right.count → Bool := Fin.addCases b.1.2 b.2
      let U' := U.advanceFixedPattern m hm s.left bₗ
      let V' := V.advanceFixedPattern m hm s.right bᵣ
      have hU' := U.advanceFixedPattern_operator_lipschitzWith m hm s.left bₗ (K := K) hU
      have hV' := V.advanceFixedPattern_operator_lipschitzWith m hm s.right bᵣ (K := K) hV
      change (activationHistoryTree A L m hm K z M ss U' V').ScoreBound (fun _ ↦ E) t
      exact ih U' V' hU' hV' (fun q hq ↦ hδ q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hE q (List.mem_cons_of_mem _ hq))

def localStageRareCount (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (z : UnitTorus) (M t : ℝ) : ℝ :=
  ∑ i : Fin s.count, if M+s.radius.width/2 < dist (s.centre i) z then 0 else
    (physicalActivationScoreEvent m hm s.radius U (s.centre i)).indicator (fun _ ↦ (1 : ℝ)) t

theorem localStageRareCount_nonneg (s : ScreeningLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (z : UnitTorus) (M t : ℝ) :
    0 ≤ localStageRareCount s m hm U z M t := by
  unfold localStageRareCount
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  · exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

def localStageScoreFactor (q : ScreeningRadius) (K : ℝ≥0) (A L : ℝ) : ℝ :=
  (physicalActivationScoreConstant q K : ℝ)*(8*(A*L)^2)

theorem localStageRareCount_left (s : PhysicalCoupledLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (z : UnitTorus) (M t : ℝ) :
    localStageRareCount s.left m hm U z M t =
      localStageRareCount s.leftPrivate m hm U z M t+localStageRareCount s.common m hm U z M t := by
  unfold localStageRareCount
  change (∑ i : Fin (s.leftCount+s.commonCount), _) = _
  rw [Fin.sum_univ_add]
  simp only [left,leftPrivate,common,Fin.addCases_left,Fin.addCases_right]

theorem localStageRareCount_right (s : PhysicalCoupledLocationStage)
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection ℝ) (z : UnitTorus) (M t : ℝ) :
    localStageRareCount s.right m hm U z M t =
      localStageRareCount s.rightPrivate m hm U z M t+localStageRareCount s.common m hm U z M t := by
  unfold localStageRareCount
  change (∑ i : Fin (s.rightCount+s.commonCount), _) = _
  rw [Fin.sum_univ_add]
  simp only [right,rightPrivate,common,Fin.addCases_left,Fin.addCases_right]

theorem sum_activationBatch_relativeScore_le (s : PhysicalCoupledLocationStage)
    (A L m : ℝ) (hm : 0 < m) (U V : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (z : UnitTorus) (M t : ℝ) :
    (∑ i : Fin s.batchSize, (s.activationBatch A L m hm U V K z M i).relativeScore t) ≤
      localStageScoreFactor s.radius K A L*(localStageRareCount s.left m hm U z M t+
        localStageRareCount s.right m hm V z M t) := by
  let c := localStageScoreFactor s.radius K A L
  have hc : 0 ≤ c := by dsimp [c,localStageScoreFactor]; positivity
  have h (U' : ScreeningPotentialSection ℝ) (y : UnitTorus) :
      (physicalSpatialActivationDecision A L m hm s.radius U' K z y M).relativeScore t =
        c*(if M+s.radius.width/2 < dist y z then 0 else
          (physicalActivationScoreEvent m hm s.radius U' y).indicator (fun _ ↦ (1 : ℝ)) t) := by
    rw [physicalSpatialActivationDecision_relativeScore]
    split
    · rw [mul_zero]
    · by_cases hRare : t ∈ physicalActivationScoreEvent m hm s.radius U' y
      · rw [indicator_of_mem hRare,indicator_of_mem hRare,mul_one]
        rfl
      · rw [indicator_of_not_mem hRare,indicator_of_not_mem hRare,mul_zero]
  change (∑ i : Fin (s.leftCount+(s.rightCount+s.commonCount)), _) ≤ _
  rw [Fin.sum_univ_add,Fin.sum_univ_add,localStageRareCount_left,localStageRareCount_right]
  simp only [activationBatch,Fin.addCases_left,Fin.addCases_right,h,← Finset.mul_sum]
  change c * localStageRareCount s.leftPrivate m hm U z M t +
      (c * localStageRareCount s.rightPrivate m hm V z M t+c * localStageRareCount s.common m hm U z M t) ≤ _
  have h₀ := mul_nonneg hc (localStageRareCount_nonneg s.common m hm V z M t)
  change _ ≤ c * ((localStageRareCount s.leftPrivate m hm U z M t+localStageRareCount s.common m hm U z M t)+
    (localStageRareCount s.rightPrivate m hm V z M t+localStageRareCount s.common m hm V z M t))
  linarith only [h₀]

def historyRelativeRareCount (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M t : ℝ) :
    (ss : List ScreeningLocationStage) → ScreeningPotentialSection ℝ → ScreeningLocationHistory ss → ℝ
  | [],_,_ => 0
  | s::ss,U,b =>
      localStageScoreFactor s.radius K A L*localStageRareCount s m hm U z M t +
        historyRelativeRareCount A L m hm K z M t ss (U.advanceFixedPattern m hm s b.1) b.2

theorem activationHistoryTree_score_le_marginal_counts (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0)
    (z : UnitTorus) (M t : ℝ) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (h : ActivationDecisionTree.History (batchHistorySize ss)) :
    let b := historyEquivBatch ss h
    (activationHistoryTree A L m hm K z M ss U V).score t h ≤
      historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss b)+
        historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss b) := by
  intro b
  induction ss generalizing U V with
  | nil =>
      change (0 : ℝ) ≤ 0+0
      norm_num
  | cons s ss ih =>
      let a := ActivationDecisionTree.splitBatchHistory s.batchSize h
      let b' := s.patternEquivBatch.symm a.1
      let U' := U.advanceFixedPattern m hm s.left (Fin.addCases b'.1.1 b'.2)
      let V' := V.advanceFixedPattern m hm s.right (Fin.addCases b'.1.2 b'.2)
      unfold activationHistoryTree
      rw [ActivationDecisionTree.score_prependBatch]
      have hPrefix := s.sum_activationBatch_relativeScore_le A L m hm U V K z M t
      have hTail := ih U' V' a.2
      change (∑ i : Fin s.batchSize, (s.activationBatch A L m hm U V K z M i).relativeScore t) +
        (activationHistoryTree A L m hm K z M ss U' V').score t a.2 ≤
          (localStageScoreFactor s.radius K A L*localStageRareCount s.left m hm U z M t+
            historyRelativeRareCount A L m hm K z M t (ss.map left) U' (leftHistory ss (historyEquivBatch ss a.2)))+
            (localStageScoreFactor s.radius K A L*localStageRareCount s.right m hm V z M t+
              historyRelativeRareCount A L m hm K z M t (ss.map right) V' (rightHistory ss (historyEquivBatch ss a.2)))
      linarith only [hPrefix,hTail]

end PhysicalCoupledLocationStage
end FixedMass
