import Critical.TangentFlowSpaceDual

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpaceCoveredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


def InRange (q : Plan β) (N B θ c F : ℝ) : Prop :=
  Reachable q N B θ c F ∧ 4000257 ≤ Cubic.Warm.reach N

theorem inRange (q : Plan β) (B : ℝ) {c F : ℝ} (hc : 0 < c) (hf : 0 ≤ F) :
    ∀ᶠ N in atTop, ∀ {θ : ℝ}, θ ≤ 1/100000000 → InRange q N B θ c F := by
  filter_upwards [reachable q B hc hf,
    Cubic.Warm.reach_large.eventually (eventually_ge_atTop 4000257)] with N hu hr θ ht
  exact ⟨hu ht,hr⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem trial_dual {c F a b : ℝ} (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (hx : InRange q N B θ c F)
    (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hm : MovingProbes m) (hu : w.2.1.2.1 ≤ 1) :
    let z := h.geometry d.fit hg hq
    let p := z.budget h.ready
    ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
      ∀ j, ∀ hj : j < p.J, let H := d.request p z.size x X j
        d.DualMoments X hj p.g H c F → d.SwitchMoments X j p.g H := by
  intro z p x X i hi H hf
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) p hz x X (Nat.le_of_lt hi)
  have ht := d.trial_request h hg hq ha hb x (Nat.le_of_lt hi)
  exact hf.switches h hx.1 hx.2 hs hr hm hg.le hu hh ht

end Board
end Gauge
end Critical.Shield.Method.Vary
