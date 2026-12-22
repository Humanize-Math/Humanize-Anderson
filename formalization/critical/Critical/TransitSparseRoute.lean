import Critical.TransitSparseBoardTrim
import Critical.AnnulusPointRoute
import Critical.TangentFlowGuardPass

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseRouteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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


open TwoLoop.Return.Difference

def RouteTrials (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (a b : ℝ) : Prop :=
  let z := h.geometry d.fit hg hq
  let p := z.budget h.ready
  ∀ x : TangentV, let X := Tangent.Match.trial a b p.g x
    ∀ j < p.J, let H := d.request p z.size x X j
      d.SwitchMoments X j p.g H ∧ d.PointRoute X j p.g H

variable {d} in
theorem RouteTrials.mixed {h : Regime C N θ} {hg : 0 < w.2.1.2.1}
    {hq : w.2.1.2.1^2*N ≤ 64} {a b : ℝ} (p : d.RouteTrials h hg hq a b)
    (hs : d.SafeCost) (hr : ReadySwitch s) (ha : |a| ≤ N)
    (hb : |b| ≤ (2+C)*(w.2.1.2.1^2)^2)
    (hmv : MovingProbes m) (hplate : w ∈ Plate β J A)
    (hy : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (hθ : θ ≤ 1/400000)
    (hN : 10*R ≤ Cubic.allowanceScale N ∧ Cubic.LargeScale N ∧ Cubic.Afford N)
    (hroom : PointRoom N) (hcharge : Reading.charge ≤ C) :
    d.MixedPasses h hg hq a b := by
  intro x X i hi H
  obtain ⟨⟨K,hK,hf,hc⟩,hp⟩ := p x i hi
  let z := h.geometry d.fit hg hq
  have hz : 0 ≤ z.size :=
    mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)
  have hh : 0 ≤ H := request_pos (d:=d) (z.budget h.ready) hz x X (Nat.le_of_lt hi)
  have hm := d.trial_request h hg hq ha hb x (Nat.le_of_lt hi)
  have hb' : d.MixedMoments X i w.2.1.2.1 H := by
    refine ⟨K,hK,hf,?_⟩
    intro l hl
    obtain ⟨hu,hj,hv⟩ := hc l hl
    have he := d.guard_slot hr hs hi hl.2 hh hm
    exact ⟨hu,he.jump hv hj (cube_lower (h₀) hr.1) hh⟩
  have hl := (hb'.localMoments hi hplate hN.1 hy).measured hi hg.le hh hN.2.1 h hθ hmv
  obtain ⟨hf',_⟩ := hl.passes hi hg.le hh hN.2.2
  have hm' := hf'.mean hi hmv
  exact ⟨hb',hp.point h hg hq hh hroom hcharge hm'⟩
end Board
end Gauge
end Critical.Shield.Method.Vary
