import Critical.ContactQuarterComparison

/-! Testing two prescribed samples on a fixed two-point space
makes the constants independent of the number of noise coordinates. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)

def duo (f : Bool → Ω) : Contact Bool δ where
  s := y.s
  b := {
    ref := y.b.ref
    V := y.b.V ∘ f
    symm := fun t => y.b.symm (f t)
    meas := fun _ => measurable_of_finite _
  }
  a := y.a
  principal := y.principal
  pos := y.pos
  gap := fun t => y.gap (f t)

theorem duo_read (f : Bool → Ω) (b : Bool) (x v : UnitTorus) :
    (y.duo f).rawKernel (le_refl (1/4:ℝ)) b (x,v) =
      y.rawKernel (le_refl (1/4:ℝ)) (f b) (x,v) := by
  have he : (y.duo f).G b = y.G (f b) :=
    ((y.duo f).inverse b).unique (y.inverse (f b))
  rw [(y.duo f).quarter_sandwich,y.quarter_sandwich,he]
  rfl

end Critical.Trajectory.FirstContact.Contact
