import PaperAlignment.ShapeSweepFinish
import PaperAlignment.ShapeOnly
import PaperAlignment.ShapeMovedFinal
import PaperAlignment.ShapeDriftFinal
import PaperAlignment.ShapeJumpFinal

/-! Universality of the centered critical family on arbitrary white-noise spaces.
Only the interpolation argument uses a standard Borel realization. Finite
physical laws and the canonical centering transfer between realizations. -/
noncomputable section
namespace Critical.Shape
open PAM4D FixedMass MeasureTheory Filter Topology VaryEndpoint Modes
open scoped FixedMass
open Shield.Method.Vary
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

theorem standard_comparison {Ξ : Type} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    [Nonempty Ξ] {Q : ProbabilityMeasure Ξ}
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ξ))
    (φ ψ : UnitTorusMollifier) (u : ℝ) : BoundedComparison φ ψ V u := by
  apply Sweep.finish_comparison V φ ψ u
  intro β q m B J K₀ hb family hT hh hδ hu hgauge hJ broad
  exact Sweep.finish_jobs V φ ψ m hb family hT hh hδ hu hgauge broad
    (ShapeGauges.Move.moved_schedule V φ ψ m hb family hT hh hδ hu hgauge hJ broad)
    (ShapeGauges.drift_schedule V φ ψ m hb family hT hh hδ hu hgauge hJ broad)
    (ShapeGauges.jump_schedule V φ ψ m hb family hT hh hδ hu hgauge J broad)

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}

theorem bounded_comparison (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (u : ℝ) : BoundedComparison φ ψ W u := by
  obtain ⟨Q,⟨V⟩⟩ := countable_white_noise W
  intro t
  obtain ⟨i,x,c,hi,hx,hnear⟩ := standard_comparison V φ ψ u t
  refine ⟨i,x,c,hi,hx,?_⟩
  simp_rw [atMass,referenceMass_eq_of_whiteNoiseLaw φ W V,
    physicalLaw_eq_of_whiteNoiseLaw φ W V,Frame.law_eq_of_whiteNoiseLaw ψ W V]
  exact hnear

open Single

/-- All shapes with the same corrected coordinate and mass determine the
same law. One reference decoder recovers both parameters from any shape. -/
theorem universality (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∀ ψ : UnitTorusMollifier,
    (∀ φ, criticalLaw φ W = criticalLaw ψ W) ∧
    (∀ φ, KernelRecovers (criticalLaw φ W) (decoder ψ W)) ∧
    ∀ (φ χ : UnitTorusMollifier) (θ m θ' m' : ℝ),
      (criticalLaw φ W θ m = criticalLaw χ W θ' m' ↔ θ = θ' ∧ m = m') ∧
      ((θ,m) ≠ (θ',m') →
        (criticalLaw φ W θ m : Measure Fourier) ⟂ₘ (criticalLaw χ W θ' m' : Measure Fourier)) ∧
      ∀ t : ℝ, 0 < t →
        (orderLaw t (criticalLaw φ W θ m) = orderLaw t (criticalLaw χ W θ' m') ↔
          θ = θ' ∧ m = m') ∧
        ((θ,m) ≠ (θ',m') → (orderLaw t (criticalLaw φ W θ m) : Measure Fourier) ⟂ₘ
          (orderLaw t (criticalLaw χ W θ' m') : Measure Fourier)) := by
  intro ψ
  exact finite_only (fun φ θ => bounded_comparison W φ ψ (θ-correction φ))

end Critical.Shape
end
