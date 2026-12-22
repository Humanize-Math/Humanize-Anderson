import Critical.AnnulusContact
import Critical.TransitArcLegKernelApply

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcLegModelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}


open LinearFlow.Meter

theorem reaction_free {t : ℝ} {x : Coordinates.Kinetic} {b : Modes.Sample Ω}
    (h : Secure b t x K) (z : Ω) :
    IsUnit (denominator (principal b.ref) (screen t x) (b.V z)) ∧
    green (principal b.ref) (screen t x) (b.V z) = reaction b t x z := by
  have he : ∀ f, denominator (principal b.ref) (screen t x) (b.V z) f =
      addBounded (b.A z) (screen t x) (lift f) := by
    intro f
    rw [denominator,ContinuousLinearMap.add_apply,principal_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply]
    change _ = (b.ref.D (lift f) + b.V z (free.G f)) + screen t x (free.G f)
    rw [add_assoc]
  obtain ⟨hu,hh⟩ := normalized (h.solve z).1 he
  exact ⟨hu,hh.symm⟩

def reaction_model {t : ℝ} {x : Coordinates.Kinetic} {b : Modes.Sample Ω}
    (h : Secure b t x K) : Elliptic b.V (reaction b t x) K where
  a := principal b.ref
  L := screen t x
  unit z := (reaction_free h z).1
  val z := (reaction_free h z).2
  symm z := h.symmetric z
  upper z := (h.solve z).2

end Critical.Shield.Method.Vary.Lens.Annular
