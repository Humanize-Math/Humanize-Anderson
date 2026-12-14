import FixedMass.PhysicalFrozenCandidateGaussianPhase
import PAM4D.TorusNumericalPositivity

/-! The untruncated frozen potentials are self-adjoint even on histories
at which the real screening field was truncated. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalFrozenCandidateSymmetry_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def frozenPhysicalCandidatePotential (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss)
    (stage : ScreeningLocationStage) (U : ScreeningPotentialSection ℝ) (b : Fin stage.count → Bool) :
    UnitTorusOperator :=
  -(torusMultiplication (rawPotential strength ε noise - ContinuousMap.const UnitTorus (counterterm : ℂ)) +
    screeningLocationHistoryCorrection m hm ss history -
      (physicalCandidateOnlyIncrement m hm stage.radius U).operator (0,stage.marked (stage.forcedMarks b)))

theorem frozenPhysicalCandidatePotential_inner_symmetric
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss)
    (stage : ScreeningLocationStage) (U : ScreeningPotentialSection ℝ) (b : Fin stage.count → Bool)
    (u v : UnitTorusL2) :
    let X := frozenPhysicalCandidatePotential strength ε counterterm noise m hm ss history stage U b
    ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ := by
  intro X
  let F := rawPotential strength ε noise - ContinuousMap.const UnitTorus (counterterm : ℂ)
  let C := screeningLocationHistoryCorrection m hm ss history
  let W := physicalCandidateOnlyIncrement m hm stage.radius U
  let p := ((0 : ℝ),stage.marked (stage.forcedMarks b))
  have hF (x : UnitTorus) : conj (F x) = F x := by
    simp only [F,ContinuousMap.sub_apply,ContinuousMap.const_apply,map_sub,rawPotential,
      ContinuousMap.coe_mk,Complex.conj_ofReal]
  have h₁ : ⟪torusMultiplication F u,v⟫_ℂ = ⟪u,torusMultiplication F v⟫_ℂ :=
    (torusMultiplication_symmetric F hF u v).symm
  have h₂ : ⟪C u,v⟫_ℂ = ⟪u,C v⟫_ℂ :=
    screeningLocationHistoryCorrection_inner_symmetric m hm ss history u v
  have h₃ : ⟪W.operator p u,v⟫_ℂ = ⟪u,W.operator p v⟫_ℂ := W.operator_inner_symmetric p u v
  change ⟪(-(torusMultiplication F+C-W.operator p)) u,v⟫_ℂ =
    ⟪u,(-(torusMultiplication F+C-W.operator p)) v⟫_ℂ
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,h₁,h₂,h₃]

end FixedMass
