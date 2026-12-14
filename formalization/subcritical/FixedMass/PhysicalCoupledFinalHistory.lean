import FixedMass.PhysicalCoupledRealizedMarginals

/-! Separate the last candidate-only stage from the earlier complete
screening stages in the same realized two-copy history. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass
namespace PhysicalCoupledLocationStage

def splitHistoryLast (s : PhysicalCoupledLocationStage) :
    (ss : List PhysicalCoupledLocationStage) → History (ss++[s]) → History ss × s.Pattern
  | [],b => ((),b.1)
  | _::ss,b =>
      let r := splitHistoryLast s ss b.2
      ((b.1,r.1),r.2)

def splitHistoryMarksLast (s : PhysicalCoupledLocationStage) :
    (ss : List PhysicalCoupledLocationStage) → HistoryMarks (ss++[s]) → HistoryMarks ss × s.Marks
  | [],b => ((),b.1)
  | _::ss,b =>
      let r := splitHistoryMarksLast s ss b.2
      ((b.1,r.1),r.2)

theorem sharedInputs_prefix
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hS : SharedInputs m hm p q (ss++[s]) U V) : SharedInputs m hm p q ss U V := by
  induction ss generalizing U V with
  | nil => trivial
  | cons a ss ih =>
      refine ⟨hS.1,fun b ↦ ?_⟩
      exact ih _ _ (hS.2 b)

theorem sharedInputs_last_after_frozen_prefix
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ)
    (hS : SharedInputs m hm p q (ss++[s]) U V) (b : History ss) :
    let U' := physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))
    let V' := physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))
    ∀ i, screeningEnergy m hm s.radius U' p (s.commonCentre i) =
      screeningEnergy m hm s.radius V' q (s.commonCentre i) := by
  induction ss generalizing U V with
  | nil => exact hS.1
  | cons a ss ih => exact ih _ _ (hS.2 b.1) b.2

theorem splitHistoryLast_realizedHistory
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (m : ℝ) (hm : 0 < m) (p : Ω) (q : Ξ)
    (ss : List PhysicalCoupledLocationStage) (s : PhysicalCoupledLocationStage)
    (U : ScreeningPotentialSection Ω) (V : ScreeningPotentialSection Ξ) (u : HistoryMarks (ss++[s])) :
    let v := splitHistoryMarksLast s ss u
    let b := realizedHistory m hm p q ss U V v.1
    let U' := physicalScreeningPath m hm U (screeningLocationHistorySteps (ss.map left) (leftHistory ss b))
    let V' := physicalScreeningPath m hm V (screeningLocationHistorySteps (ss.map right) (rightHistory ss b))
    splitHistoryLast s ss (realizedHistory m hm p q (ss++[s]) U V u) =
      (b,s.pattern m hm U' V' p q v.2) := by
  induction ss generalizing U V with
  | nil => rfl
  | cons a ss ih =>
      intro v b U' V'
      let b₀ := a.pattern m hm U V p q u.1
      let U₀ := U.advanceFixedPattern m hm a.left (Fin.addCases b₀.1.1 b₀.2)
      let V₀ := V.advanceFixedPattern m hm a.right (Fin.addCases b₀.1.2 b₀.2)
      let r := splitHistoryLast s ss (realizedHistory m hm p q (ss++[s]) U₀ V₀ u.2)
      change ((b₀,r.1),r.2) = (b,s.pattern m hm U' V' p q v.2)
      rw [show r = _ from ih U₀ V₀ u.2]
      rfl

/-- Once a prefix has been frozen, its correction is constant in the
real coordinate, so its physical operator has the same Lipschitz bound
as the original truncated field. -/
theorem operator_lipschitzWith_frozenPrefix (m : ℝ) (hm : 0 < m)
    (ss : List ScreeningLocationStage) (b : ScreeningLocationHistory ss)
    (U : ScreeningPotentialSection ℝ) {K : ℝ≥0} (hU : LipschitzWith K U.operator) :
    LipschitzWith K (physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)).operator := by
  apply LipschitzWith.of_dist_le_mul
  intro t u
  rw [screeningLocationHistorySteps_operator_eq_add m hm ss b U t,
    screeningLocationHistorySteps_operator_eq_add m hm ss b U u,dist_eq_norm]
  rw [show U.operator t+screeningLocationHistoryCorrection m hm ss b -
    (U.operator u+screeningLocationHistoryCorrection m hm ss b) = U.operator t-U.operator u by abel]
  simpa only [dist_eq_norm] using hU.dist_le_mul t u

end PhysicalCoupledLocationStage
end FixedMass
