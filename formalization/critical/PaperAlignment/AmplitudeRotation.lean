import PaperAlignment.AmplitudeAxes
import PaperAlignment.AmplitudeChart

/-! No transformation of an arbitrary probability space is assumed.
A coupling with the same two marginals suffices for the diagonal
observations, also on the restricted measure of the safe event. -/
noncomputable section
namespace Critical.Amplitude
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 760000

open TwoLoop.Return.Difference TwoLoop.Physical Tangent.Match Lifts
open Shield.Pulse
open scoped InnerProductSpace
variable {f : Grid 4 → ℝ} (r : Axes) (k : Grid 4)
theorem scalar_symbol (d : ℝ) :
    matrixSymbol (principal d) (r.act k) = matrixSymbol (principal d) k := by
  rw [matrixSymbol,matrixSymbol,frequency_action,principal_form,principal_form,r.act_sq]

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {F : Z → UnitTorusOperator}

def RotationLaw (μ : Measure Z) (F : Z → UnitTorusOperator) : Prop :=
  ∀ r : Axes, ∃ π : Measure (Z × Z), MeasurePreserving Prod.fst π μ ∧
    MeasurePreserving Prod.snd π μ ∧
    ∀ᵐ z ∂π, ∀ v, r.pull (F z.1 v) = F z.2 (r.pull v)

theorem average_symmetry (hi : Integrable F μ) (hr : RotationLaw μ F) :
    (∫ z, obs (r.act k) (F z) ∂μ) = ∫ z, obs k (F z) ∂μ := by
  obtain ⟨π,h₁,h₂,he⟩ := hr r
  have hp {m : Z × Z → Z} (h : MeasurePreserving m π μ) (i : Grid 4) :
      (∫ z, obs i (F (m z)) ∂π) = ∫ z, obs i (F z) ∂μ := by
    have hu := ((obs i).integrable_comp hi).aestronglyMeasurable
    have he : AEStronglyMeasurable (fun z => obs i (F z)) (Measure.map m π) := by
      rw [h.map_eq]
      exact hu
    exact (integral_map h.measurable.aemeasurable he).symm.trans (by rw [h.map_eq])
  rw [← hp h₁,← hp h₂]
  exact integral_congr_ae (he.mono fun _ hz => obs_pull r k hz)

theorem paired_symmetry (hf : ∀ r : Axes, ∀ k, f (r.act k) = f k) :
    AxisSymmetry (Fourth.even f) := by
  apply signed_axes
  intro u l
  have he : u.act (-l) = -u.act l := by
    funext j
    simp only [Axes.act,Pi.neg_apply]
    cases u.2 j <;> simp
  rw [Fourth.even_apply,Fourth.even_apply,← he,hf,hf]

#print axioms average_symmetry
end Critical.Amplitude
