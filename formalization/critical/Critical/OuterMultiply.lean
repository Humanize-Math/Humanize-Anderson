import Critical.OuterProducts
import Critical.OuterChaos

/-!
# Multiplying the first-contact correctors by the original noise

The constant depends only on the radius and the pointwise bound of the
mollifier. The random input and the multiplication operator are built
on the same probability space, with the same white noise.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {a : Setup Ω}

theorem ClosedChaos.multiply {U : Ω → UnitTorusL2} {B : ℝ} (h : ClosedChaos W U)
    (hf : a.field = φ.sample W a.i.ε) (hc : a.i.ε * φ.radius < 1 / 2)
    (hb : Stay.Second (P : Measure Ω) U B) :
    Stay.Second (P : Measure Ω) (fun x => a.X x (U x)) (noiseCost φ * B / a.i.ε^4) :=
  h.multiply_of_scalar hf hc hb (fun {_} hZ => chaos_two W hZ)
    (fun v {_} hZ => ⟨chaos_integrable W v hZ,chaos_bound W v hZ⟩)

end Critical.Trajectory.FirstContact.Outer
