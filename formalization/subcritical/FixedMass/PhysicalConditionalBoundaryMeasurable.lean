import FixedMass.PhysicalCoupledGaussianMarksLaw
import FixedMass.PhysicalInverseLocalAnalytic

/-! The analytic real boundary tested at the realized conditional
history is a bounded measurable phase under the actual conditional law. -/

open Function MeasureTheory PAM4D
open scoped BigOperators FixedMass InnerProductSpace

namespace FixedMass
noncomputable section

local instance physicalConditionalBoundaryMeasurable_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_localGaussianPhase_realBoundary
    {J : Type*} (m : ℝ) (hm : 0 < m) (X D : UnitTorusOperator)
    (hX : ∀ u v, ⟪X u,v⟫_ℂ = ⟪u,X v⟫_ℂ)
    (hD : ∀ u v, ⟪D u,v⟫_ℂ = ⟪u,D v⟫_ℂ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (g : ℝ)
    (s : Finset J) (f : J → UnitTorusL2) :
    Continuous (fun t : ℝ ↦ localGaussianPhase m hm X D σ η g s f (t : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let F := localGaussianPhase m hm X D σ η g s f
  have hF : ContinuousAt F (t : ℂ) :=
    (differentiableAt_localGaussianPhase m hm X D hX hD hσ hη g s f (z := (t : ℂ)) (by simp)).continuousAt
  change ContinuousAt (F ∘ Complex.ofReal) t
  exact ContinuousAt.comp (f := Complex.ofReal) (x := t) hF Complex.continuous_ofReal.continuousAt

theorem PhysicalCoupledLocationStage.measurable_realizedHistory_localGaussianPhase
    {J : Type*} (m : ℝ) (hm : 0 < m) (ss : List PhysicalCoupledLocationStage)
    (U V : ScreeningPotentialSection ℝ) (X : History ss → UnitTorusOperator) (D : UnitTorusOperator)
    (hX : ∀ b u w, ⟪X b u,w⟫_ℂ = ⟪u,X b w⟫_ℂ) (hD : ∀ u w, ⟪D u,w⟫_ℂ = ⟪u,D w⟫_ℂ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (g : ℝ) (s : Finset J) (f : J → UnitTorusL2) :
    Measurable (fun p : ℝ × HistoryMarks ss ↦
      localGaussianPhase m hm (X (realizedHistory m hm p.1 p.1 ss U V p.2)) D σ η g s f (p.1 : ℂ)) :=
  measurable_realizedHistory_phase m hm ss U V
    (fun t b ↦ localGaussianPhase m hm (X b) D σ η g s f (t : ℂ))
    (fun b ↦ (continuous_localGaussianPhase_realBoundary m hm (X b) D (hX b) hD hσ hη g s f).measurable)

end
end FixedMass
