import Critical.SpatialFourthInputs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance spatialFourthPowerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthPowerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


namespace PlaneCost
/-- Nonnegative price measured against one fixed exponential scale. -/
structure Cap (d : ℝ) (i : ℕ) (u : ℝ) : Prop where
  nn : 0 ≤ u
  le : u ≤ d^i

namespace Cap
variable {d u v : ℝ} {a b : ℕ}

theorem init (hu : 0 ≤ u) (h : u ≤ d) : Cap d 1 u := ⟨hu, by simpa only [pow_one] using h⟩

theorem unit (d : ℝ) : Cap d 0 1 := ⟨zero_le_one,(pow_zero d).ge⟩

theorem mul (hu : Cap d a u) (hv : Cap d b v) : Cap d (a+b) (u*v) :=
  ⟨mul_nonneg hu.nn hv.nn,(mul_le_mul hu.le hv.le hv.nn (hu.nn.trans hu.le)).trans_eq
    (pow_add d a b).symm⟩

theorem add (hu : Cap d a u) (hv : Cap d b v) (hd : 2 ≤ d) : Cap d (a+b+1) (u+v) := by
  have he : 1 ≤ d := by linarith
  refine ⟨add_nonneg hu.nn hv.nn,?_⟩
  have hu' := hu.le.trans (pow_le_pow_right₀ he (Nat.le_add_right a b))
  have hv' := hv.le.trans (pow_le_pow_right₀ he (Nat.le_add_left b a))
  rw [pow_succ]
  refine (add_le_add hu' hv').trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hd (pow_nonneg (zero_le_one.trans he) _)

theorem power (hu : Cap d a u) (n : ℕ) : Cap d (a*n) (u^n) :=
  ⟨pow_nonneg hu.nn n,(pow_le_pow_left₀ hu.nn hu.le n).trans_eq (pow_mul d a n).symm⟩

theorem extend (hu : Cap d a u) (hd : 2 ≤ d) (h : a ≤ b) : Cap d b u :=
  ⟨hu.nn,hu.le.trans (pow_le_pow_right₀ (by linarith : 1 ≤ d) h)⟩

end Cap
end PlaneCost

end Room
end Gauge
end Critical.Shield.Method.Vary
