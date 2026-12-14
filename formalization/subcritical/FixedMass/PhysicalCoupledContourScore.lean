import FixedMass.PhysicalCoupledActivationTree
import FixedMass.PhysicalInsertedGaussianScore

/-! The derivative of the actual conditional density used in the contour
integral is exactly the verified finite physical insert score. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalCoupledContourScore_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PhysicalCoupledLocationStage

set_option maxHeartbeats 1300000 in
theorem ae_sum_abs_deriv_insertedGaussianHistory_le
    (A L m : ℝ) (hm : 0 < m) (K : ℝ≥0) (z : UnitTorus) (M E B : ℝ) (hE : 0 ≤ E)
    (ss : List PhysicalCoupledLocationStage) (U V : ScreeningPotentialSection ℝ)
    (q : ScreeningRadius) (hqδ : 0 < q.delta) (v : ℝ≥0) (x : UnitTorus)
    (P : History ss → ScreeningPotentialSection ℝ) (hP : ∀ b, LipschitzWith K (P b).operator)
    (F : ℝ → History ss → ℝ) (hF₀ : ∀ t b, 0 ≤ F t b) (hF : ∀ t b, F t b ≤ B) :
    let tree := activationHistoryTree A L m hm K z M ss U V
    let w (b : History ss) (t : ℝ) := gaussianPDFReal 0 v t*historyWeight m hm t t ss U V b*
      activationProbability q.delta (screeningEnergy m hm q (P b) t x)
    let I (b : History ss) (t : ℝ) :=
      (physicalActivationScoreEvent m hm q (P b) x).indicator (fun _ ↦ (1 : ℝ)) t
    let C (b : History ss) (t : ℝ) := |t| / (v : ℝ) +
      (physicalActivationScoreConstant q K : ℝ)*(8+32*Real.exp 2) +
      historyRelativeRareCount A L m hm K z M t (ss.map left) U (leftHistory ss b) +
      historyRelativeRareCount A L m hm K z M t (ss.map right) V (rightHistory ss b)
    (∀ᵐ t : ℝ, tree.HasDerivs t) →
    (∀ᵐ t : ℝ, tree.ScoreBound (fun _ ↦ E) t) →
    ∀ᵐ t : ℝ, (∑ b : History ss, |deriv (w b) t| * F t b) ≤
      (∑ b : History ss, gaussianPDFReal 0 v t*historyWeight m hm t t ss U V b*
        (I b t*C b t)*F t b) + gaussianPDFReal 0 v t*(2*(batchHistorySize ss : ℝ)*E)*B := by
  intro tree w I C hD hS
  let e := historyEquivBatch ss
  let P' (a : ActivationDecisionTree.History (batchHistorySize ss)) := P (e a)
  let d (a : ActivationDecisionTree.History (batchHistorySize ss)) :=
    physicalActivationDecision A L m hm q (P' a) K x
  let ρ := gaussianPDFReal 0 v
  have hDeriv := ae_hasDerivAt_physical_insertedHistoryWeight tree v A L m hm q hqδ
    P' K (fun a ↦ hP (e a)) x hD
  filter_upwards [hDeriv,hS] with t ht htS
  have hW (a : ActivationDecisionTree.History (batchHistorySize ss)) (u : ℝ) :
      tree.insertedWeight ρ (fun b ↦ (d b).probability) u a = w (e a) u := by
    unfold ActivationDecisionTree.insertedWeight
    rw [show tree.weight u a = historyWeight m hm u u ss U V (e a)
      from activationHistoryTree_weight_eq A L m hm K z M u ss U V a]
    rfl
  have hDeriv' (a : ActivationDecisionTree.History (batchHistorySize ss)) :
      deriv (w (e a)) t =
        tree.insertedWeightDeriv ρ (deriv ρ) (fun b ↦ (d b).probability)
          (fun b ↦ (d b).probabilityDeriv) t a := by
    rw [← funext (hW a)]
    exact (ht a).deriv
  have hTerm (a : ActivationDecisionTree.History (batchHistorySize ss)) :
      ρ t*tree.weight t a*
        (I (e a) t*(|t| / (v : ℝ)+(physicalActivationScoreConstant q K : ℝ)*
          (8+32*Real.exp 2)+tree.score t a))*F t (e a) ≤
        ρ t*historyWeight m hm t t ss U V (e a)*(I (e a) t*C (e a) t)*F t (e a) := by
    rw [show tree.weight t a = historyWeight m hm t t ss U V (e a)
      from activationHistoryTree_weight_eq A L m hm K z M t ss U V a]
    have hScore := activationHistoryTree_score_le_marginal_counts A L m hm K z M t ss U V a
    have hI : 0 ≤ I (e a) t := indicator_nonneg (fun _ _ ↦ zero_le_one) t
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hI)
      (mul_nonneg (gaussianPDFReal_nonneg ..) (historyWeight_nonneg m hm t t ss U V _))) (hF₀ _ _)
    dsimp only [C]
    have hEq : e a = historyEquivBatch ss a := rfl
    rw [hEq]
    linarith only [hScore]
  have hScore := sum_abs_physical_insertedHistoryWeightDeriv_mul_le tree v A L m hm q hqδ
    P' K (fun a ↦ hP (e a)) x t E B hE htS (fun a ↦ F t (e a))
    (fun a ↦ hF₀ t (e a)) (fun a ↦ hF t (e a))
  calc
    _ = ∑ a : ActivationDecisionTree.History (batchHistorySize ss),
        |tree.insertedWeightDeriv ρ (deriv ρ) (fun b ↦ (d b).probability)
          (fun b ↦ (d b).probabilityDeriv) t a| * F t (e a) := by
      apply (Fintype.sum_equiv e _ _ fun a ↦ ?_).symm
      rw [hDeriv' a]
    _ ≤ _ := hScore
    _ ≤ (∑ a : ActivationDecisionTree.History (batchHistorySize ss),
        ρ t*historyWeight m hm t t ss U V (e a)*(I (e a) t*C (e a) t)*F t (e a)) +
          ρ t*(2*(batchHistorySize ss : ℝ)*E)*B :=
      add_le_add_right (Finset.sum_le_sum fun a _ ↦ hTerm a) _
    _ = _ := by
      rw [Fintype.sum_equiv e _ (fun b ↦
        ρ t*historyWeight m hm t t ss U V b*(I b t*C b t)*F t b) (fun _ ↦ rfl)]

end PhysicalCoupledLocationStage
end FixedMass
