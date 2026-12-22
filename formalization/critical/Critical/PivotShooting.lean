import Critical.PivotReadings
import Critical.PivotOuter

/-! The two scalar shifts and the linear endpoint map determine the
same direction as the initial coordinates, with the time parameter
running backwards and the noise parameter equal to √q. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotShootingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


def reverseVelocity (s g : ℝ) (x : Velocity MatrixData) : State :=
  (-(x.2.1 / s^2), -x.2.2.1 / (2*g), -x.2.2.2)

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)

variable (he : Estimates (T.m 0) (T.b 0) C d N g)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)

def pivot (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (he : Estimates (T.m 0) (T.b 0) C d N g)
  (hf : Matched (T.m 0) (T.b 0) C d N g a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b) : Pivot C N where
  width := N^θ
  ready := h.ready
  p := h.geometry p hg hq
  t := Readings.shoot ht hi hf.mass hf.variance
  shift := a / Tangent.Radii.radius N A θ 0 ^ 2
  slope := b
  d := d
  main := he.lead
  drift := hf.drift
  start := p.origin.1
  scalar := by
    change |a / Tangent.Radii.radius N A θ 0 ^ 2| * Tangent.Radii.radius N A θ 0 ^ 2 ≤ _
    have hs := sq_pos_of_pos (p.pos (Nat.zero_le _))
    rw [abs_div,abs_of_pos hs,div_mul_cancel₀ _ hs.ne']
    exact hf.small.trans (by linarith only [Real.add_one_le_exp N])
  strength := hq


theorem same (ρ : State) :
    (pivot h p hg hq he hf hi ht).move ρ = reverseVelocity (Tangent.Radii.radius N A θ 0) g (Tangent.Match.trial a b g (1,ρ)) := by
  change (-(a / Tangent.Radii.radius N A θ 0 ^ 2 + ρ.1 / Tangent.Radii.radius N A θ 0 ^ 2), -(b+g*ρ.2.1)/(2*g), -ρ.2.2)
    = (-((1*a+ρ.1) / Tangent.Radii.radius N A θ 0 ^ 2), -(1*b+g*ρ.2.1)/(2*g), -ρ.2.2)
  rw [one_mul,one_mul,add_div]

theorem finish (ρ : State) : (pivot h p hg hq he hf hi ht).hit ρ ↔
    T.matrix (Tangent.Radii.count N A θ) (Tangent.Match.trial a b g (1,ρ)) = 0 := Iff.rfl

theorem terminal_read {u : ℝ} (hy : y ≤ 0) (hu : 0 ≤ u) (hp : u ≤ Real.exp (A/32)) :
    (pivot h p hg hq he hf hi ht).Read A y (Tangent.Radii.count N A θ) u :=
  ⟨le_rfl,hu,hp,p.origin.2,h.last_radius p hg hq hy⟩

end Shooting
end Critical.Shield.Method.Vary
