import Critical.TransitArcShortTest

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcSidePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcSidePairSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {u D : ℝ} {L : Coordinates.Kinetic}

variable {X : ℝ}

open Shield.Alarm Shield.Alarm.Mass Seed
variable {y : UnitTorus} {R A F : ℝ} {S T V W : Op} {z' : Ω}

variable {p : Cover w} {i : Fin p.n}

variable {d' e' : Modes.Sample Ω}

variable {H K Z : ℝ}

def sideSample (d e : Modes.Sample Ω) (z z' : Ω) : Modes.Sample Bool where
  ref := d.ref
  V j := if j then e.V z' else d.V z
  meas _ := measurable_of_countable _
  symm j := by cases j; exact d.symm z; exact e.symm z'

theorem side_true (he : d.ref.D = e.ref.D) :
    (sideSample d e z z').A true = e.A z' := by
  ext f : 1
  rw [Modes.Sample.apply,Modes.Sample.apply]
  exact congrArg (· + e.V z' (f:E₀)) (congrArg (fun T : Hamiltonian => T f) he)

theorem side_secure (hd : Secure d t a M) (he : Secure e t a M)
    (h : d.ref.D = e.ref.D) :
    Secure (sideSample d e z z') t a M := by
  refine ⟨hd.positive,hd.small,hd.amount,?_⟩
  rintro (_|_) f
  · exact hd.gap z f
  rw [side_true h]
  exact he.gap z' f

theorem side_pair (b : ReplayPair d d' G G' a L w t δ B X u)
    (g : ReplayPair e e' G G' a L w t δ B X u) (z z' : Ω) :
    ReplayPair (sideSample d e z z') (sideSample d' e' z z') G G' a L w t δ B X u := by
  have he := b.kinetic.trans g.kinetic.symm
  have he' := b.kinetic'.trans g.kinetic'.symm
  refine ⟨b.large,b.lower,b.price,b.width,b.unit,b.pi,b.time,b.step,b.short,b.cube,b.narrow,
    b.cube',b.kinetic,b.kinetic',b.speed,?_,?_,?_,?_,?_,b.small,b.direction,
    side_secure b.safe g.safe he,side_secure b.safe' g.safe' he',
    fun h hh hu => side_secure (b.line h hh hu) (g.line h hh hu) he⟩
  · rintro (_|_)
    · exact b.base z
    exact g.base z'
  · rintro (_|_)
    · exact b.change z
    exact g.change z'
  · rintro (_|_) ψ k f hf
    · exact b.first z f hf
    exact g.first z' f hf
  · rintro (_|_) ψ k f hf
    · exact b.last z f hf
    exact g.last z' f hf
  rintro h hh hu (_|_) ψ k f hf
  · exact b.chord h hh hu z f hf
  exact g.chord h hh hu z' f hf

end Critical.LinearFlow.Meter
