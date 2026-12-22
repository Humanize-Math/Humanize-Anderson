import Critical.FastOrbit
import Critical.TransitArcMeanShift
import Critical.FastScreenFlux
import Critical.AlarmMassChange

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcScalarMoveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
local instance arcScalarMoveOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {L : Coordinates.Kinetic} {σ H : ℝ} {P : Ω → Op}
  {μ : Measure Ω}


variable {B N : ℝ} {y : Coordinates.Kinetic}

theorem Secure.transport_reference (h : Secure d t a H) (g : Secure d t x M)
    (hp : Mark P) : Mark (moved d t a P x) := by
  let C : OpMoment (fun _ (_ : Ω) => screen t x-screen t a) :=
    OpMoment.fixed continuousOn_const
  let E : OpMoment (fun _ (_ : Ω) => (1:Op)) := OpMoment.fixed continuousOn_const
  let Y := ((E.sub (g.frozen.mul C)).mul hp.envelope).mul (E.sub (C.mul g.frozen))
  exact ⟨fun z => h.moved_symmetric g (hp.symmetric z),
    Y.meas _ (left_mem_Icc.mpr zero_le_one),
    Y.bound,Y.nonneg,Y.size _ (left_mem_Icc.mpr zero_le_one)⟩

theorem Secure.reference_chain (h : Secure d t x M) (g : Secure d t y B)
    (P : Ω → Op) (a : Coordinates.Kinetic) :
    moved d t a P y = moved d t x (moved d t a P x) y := by
  funext z
  have he := transport_trans (U:=screen t x-screen t a) (V:=screen t y-screen t a)
    (R:=reaction d t x z) (S:=reaction d t y z)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub (h.solve z).1 (g.solve z).1)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub (g.solve z).1 (h.solve z).1) (P z)
  rw [sub_sub_sub_cancel_right] at he
  exact he

theorem Secure.reference_shift (h : Secure d t x M) (g : Secure d t y B)
    (P : Ω → Op) (a : Coordinates.Kinetic) :
    measuredShift μ N t a d P y = measuredShift μ N t x d (moved d t a P x) y := by
  unfold measuredShift tangentEntry
  rw [h.reference_chain g P a]

end Critical.LinearFlow.Meter
