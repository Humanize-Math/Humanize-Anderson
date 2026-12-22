import Critical.TangentThermalReserve

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)

open Alarm Alarm.Mass
variable (b : Contact Z δ)


local notation "Op" => UnitTorusOperator
local notation "Ends" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body

def markDiff (x : UnitTorus) (z : Z) :=
  (a.b.V z - b.b.V z) (a.G z (markedSource a x))

def onLeft (U : Z → Op) (p : Ends) (z : Z) :=
  ((b.base^2:ℝ):ℂ)*⟪markDiff a b p.1 z,U z (returned a b z (markedSource a p.2))⟫_ℂ

def onRight (U : Z → Op) (p : Ends) (z : Z) :=
  ((b.base^2:ℝ):ℂ)*⟪cooled a b p.1 z,U z (markDiff a b p.2 z)⟫_ℂ

def changeJet (U V : Z → Op) (p : Ends) (z : Z) :=
  ⟪a.G z (markedSource a p.1),(V z - U z) (a.G z (markedSource a p.2))⟫_ℂ

theorem marked_replay (he : a.b.ref.D = b.b.ref.D) {z : Z}
    (v : State) (U V : Z → Op) (p : Ends) (R : Z → Op)
    (hR : R z = sandwich b z v (U z)) :
    -⟪a.G z (markedSource a p.1),(insertion a z v + V z*a.G z) (markedSource a p.2)⟫_ℂ =
    ((b.base^2:ℝ):ℂ)*⟪cooled a b p.1 z,R z (cooled a b p.2 z)⟫_ℂ -
      onLeft a b R p z - onRight a b R p z - changeJet a U V p z := by
  let f := markedSource a p.1
  let g := markedSource a p.2
  have hh : -⟪a.G z f,(insertion a z v + V z*a.G z) g⟫_ℂ =
      ((a.base^2:ℝ):ℂ)*⟪f,sandwich a z v (V z) g⟫_ℂ :=
    (entry a z v _ f g).symm
  rw [hh,restart a b z he v _ (U z),← hR]
  unfold onLeft onRight changeJet f g
  rw [returned_cooled a b p.1,inner_sub_left,mul_sub]
  unfold markDiff
  rw [returned_cooled a b p.2,map_sub,inner_sub_right,mul_sub]
  abel

end Critical.Shield.Method.Vary.Gauge.Shot
