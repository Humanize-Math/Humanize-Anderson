import PaperAlignment.FixedMatrix

/-! A fixed measurement need not equal the physical kinetic matrix.
The measured inverse is differentiated with its own screen unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

variable (hb : Allows β w b)

def testVector (hb : Allows β w b) (k : Grid 4) (z : ℕ → Ω) : UnitTorusDomain :=
  ⟨reaction (c₀).b t₀ (kinetic b) z (e k), ((p.secure_read h hb).solve z).1.inDomain _⟩

def testDifferential (hb : Allows β w b) (v : Input) (D : (ℕ → Ω) → Operator) (k : Grid 4) (z : ℕ → Ω) :=
  let f := p.testVector h hb k z
  (-(refSum t₀ (kinetic b) k)^2) *
    (⟪kineticJet v.2.1 f + D z (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re

def testActual (hb : Allows β w b) (v : Input) (k : Grid 4) :=
  p.testDifferential h hb v (h.jet v g.surface (g.grid.firstFace y)) k

def testSecant (b : State) (w v : Input) (k : Grid 4) (t : ℝ) (z : ℕ → Ω) :=
  (p.atMatrix b k (w+t • v) z - p.atMatrix b k w z)/t

theorem fixed_screen_step (k : Grid 4) (z : ℕ → Ω) {t : ℝ} {v : Input}
    (hu : g.Room (w+t • v)) (hc : Allows β (w+t • v) b) (ht : t ≠ 0) :
    let f := p.testVector h hb k z
    reaction (hu.contact p.bound p.arc).b t₀ (kinetic b) z
      (e k+(t:ℂ) • fieldStep (g:=g) (g.grid.firstFace y) w v t z f) = (f:UnitTorusL2) := by
  intro f
  let d := hu.contact p.bound p.arc
  have he : e k = (c₀).b.A z f + screen t₀ (kinetic b) (f:UnitTorusL2) :=
    (((p.secure_read h hb).solve z).1.apply_inverse _).symm
  rw [p.field_expand h z hu ht,he]
  have hid : (c₀).b.A z f + screen t₀ (kinetic b) (f:UnitTorusL2) +
      (d.b.A z f - (c₀).b.A z f) =
      d.b.A z f + screen t₀ (kinetic b) (f:UnitTorusL2) := by abel
  rw [hid]
  exact ((p.secure_read hu hc).solve z).1.inverse_apply f

end Shot
end Gauge
end Critical.Shield.Method.Vary
