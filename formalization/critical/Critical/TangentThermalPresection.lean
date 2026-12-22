import Critical.TangentThermalPreapplied
import Critical.TangentColumnBoard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPresectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


def StripMoments (n r : ℕ) (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  d.LocalTests X hj g H c d' ∧ match j with
    | 0 => True
    | i+1 => d.LateStrip X (j:=i) hj n r H

def StripPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J C N : ℝ) (n r : ℕ) : Prop :=
  ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    θ ≤ 1/5000000000 → 2 ≤ θ*r → d.Sound n r → d.SafeCost → d.Pulses → w ∈ Plate β J A →
    ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
      |a| ≤ 2*C*Tangent.Radii.amplitude N A θ (-w.1) w.2.1.2.1 ^ 2 →
      |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ (x : TangentV) {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial a b p.g x
        let H := d.request p z.size x X j
        ∀ c F, d.StripMoments n r X hj p.g H c F → d.DirectionMoments X hj p.g H c F

theorem strip_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J C : ℝ) (hp : Collar.normalized m) (hh : 100 ≤ m.H) (n r : ℕ) :
    ∀ᶠ N in atTop, StripPrices W φ m B J C N n r := by
  filter_upwards [column_prices W φ m B J C hp hh,unit_128 W φ m B hp hh,
    room_prices W φ m B n r] with N ht hu hl
  intro A θ M w s d hθ hr he hs hj hP h hg hq a b ha ha' hb x j hi z p X H c F hx
  refine ht d hθ hs hj hP h hg hq ha ha' hb x hi c F ⟨hx.1,?_⟩
  cases j with
  | zero => trivial
  | succ i =>
    have hsc := hu d hs (by linarith only [s.pos,hP.1]) h hg hq ha hb x hi.le
    have hH : 0 ≤ H := by
      refine d.request_pos p ?_ x X hi.le
      have hn := zero_lt_one.trans_le h.ready.large
      change 0 ≤ w.2.1.2.1*N^(-1/50:ℝ)
      positivity
    exact hl d h hg hq he hr x X hi rfl hH hsc hx.2

end Board
end Gauge
end Critical.Shield.Method.Vary
