import Critical.MeterTerminalPoints
import Critical.TangentCompare

/-! A single twelve-dimensional boundary value problem supplies a
direction for all measurements at the parameter point. The path uses
log ε as time, hence the minus signs in the three physical velocities. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
open Trajectory (Rules velocities direction)
open Trajectory.Chart (moveCost)
open Lifts (MatrixData)
variable {C b : ℝ} {r : Rules}

structure Pivot (C N : ℝ) where
  width : ℝ
  ready : Tangent.Ready C N width
  p : Tangent.Geometry C N width
  t : Tangent.MatrixTrial MatrixData (p.budget ready) p.size
  shift : ℝ
  slope : ℝ
  d : ℝ
  main : |d| ≤ C
  drift : |slope + d*(p.g^2)^2| ≤ C*(p.g^2)^2*N^(-1/50:ℝ)
  start : Real.exp (-3*N) ≤ p.s 0
  scalar : |shift| * p.s 0 ^ 2 ≤ Real.exp N
  strength : p.g^2*N ≤ 64

namespace Pivot
variable (a : Pivot C N) (ρ : State)

def move : State :=
  (-(a.shift + ρ.1 / a.p.s 0 ^ 2), -(a.slope + a.p.g * ρ.2.1)/(2*a.p.g), -ρ.2.2)

def hit := a.t.endpoint (1,ρ) = 0

def series := a.t.series 1 ρ

theorem solve : ∃! ρ : State, a.hit ρ := a.t.solve 1

theorem chain :
    Tangent.Blocks (a.p.budget a.ready) (a.series ρ) a.p.size ρ.1 ρ.2.1 ‖ρ.2.2‖ := by
  simpa only [abs_one,one_mul] using a.t.chain 1 ρ

theorem end_at (he : a.hit ρ) : Tangent.Terminal (a.p.budget a.ready) (a.series ρ) :=
  a.t.terminal 1 ρ he

theorem velocities_hit (he : a.hit ρ) :
    |2*a.p.g*(a.move ρ).2.1 - a.d*(a.p.g^2)^2| ≤
      Tangent.cost C*(a.p.g^2)^2*N^(-1/200:ℝ) ∧
    ‖kinetic (a.move ρ)‖ ≤ 184*(1+C)*a.p.g^2*N^(-1/200:ℝ) := by
  obtain ⟨hl,hu,_⟩ := Tangent.Blocks.velocity (n := N) (a.chain ρ) (a.end_at ρ he)
    a.ready.large a.p.small a.drift
  constructor
  · have hh : 2*a.p.g*(a.move ρ).2.1 - a.d*(a.p.g^2)^2 =
        -(a.slope+a.p.g*ρ.2.1+a.d*(a.p.g^2)^2) := by
      change 2*a.p.g*(-(a.slope+a.p.g*ρ.2.1)/(2*a.p.g)) - _ = _
      rw [mul_div_cancel₀ _ (mul_pos zero_lt_two a.p.coupling).ne']
      ring
    rw [hh,abs_neg]
    exact hl
  change ‖-ρ.2.2‖ ≤ _
  rw [norm_neg]
  rw [abs_norm] at hu
  exact hu

theorem admissible (he : a.hit ρ) (hr : r.δ ≤ 1/400)
    (hk : 184*(1+C)*64 ≤ r.K) :
    a.move ρ ∈ velocities kinetic (moveCost r.K N r.δ) := by
  have hn := a.ready.large
  have hc := a.ready.constant
  have hm := Real.rpow_le_rpow_of_exponent_le hn
    (show (-1/200:ℝ) ≤ -(2*r.δ) by linarith only [hr])
  refine (a.velocities_hit ρ he).2.trans ?_
  rw [moveCost,le_div_iff₀ (zero_lt_one.trans_le hn),mul_right_comm _ _ N, mul_assoc _ (a.p.g^2) N]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left a.strength (by positivity)).trans hk) hm
    (Real.rpow_nonneg (zero_le_one.trans hn) _) ((by positivity : 0 ≤ 184*(1+C)*64).trans hk)

theorem input_le : a.p.size ≤ 1 :=
  (mul_le_of_le_one_right a.p.coupling.le
    (Real.rpow_le_one_of_one_le_of_nonpos a.ready.large (by norm_num))).trans
      (a.p.weak.trans (Real.rpow_le_one_of_one_le_of_nonpos a.ready.large (by norm_num)))

theorem all_decay (he : a.hit ρ) (i : ℕ) (hi : i ≤ a.p.J) :
    (a.series ρ).D i ≤ 4*(1+C) * (a.p.s 0/a.p.s i)^(1/4:ℝ) := by
  have hc := a.ready.constant
  exact ((a.chain ρ).decay (a.end_at ρ he) i hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0 ≤ 4*(1+C))
      a.input_le) (a.p.positive i hi).le)

end Pivot
end Critical.Shield.Method.Vary
