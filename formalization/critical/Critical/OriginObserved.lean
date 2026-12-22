import Critical.OriginMomentTests
import Critical.PivotMeasured

/-! The centered physical sample and the insertion extended by
zero off the safe set reproduce exactly the two measured rows. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotOriginObservedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Physical
namespace Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "k₀" => s.grid.firstFace y
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)
variable (hw : ∀ᶠ u in 𝓝 w, s.Room u) (σ : ℝ)

def centeredMode (z : ℕ → Ω) :=
  Tangent.Match.constantMode (c₀) z - ∫ u, Tangent.Match.constantMode (c₀) u ∂ν₀

def tangentMode (a b : ℝ) :=
  (E₀).indicator fun z => obs 0 (p.forwardMap h σ z (1,a,b,0))

theorem mix_mode (a b : ℝ) :
    (fun z => p.centeredMode h z * p.tangentMode h σ a b z) =
      (E₀).indicator (fun z => p.centeredMode h z * obs 0 (p.forwardMap h σ z (1,a,b,0))) := by
  funext z
  by_cases hz : z ∈ (E₀) <;> simp [tangentMode,hz]

theorem observed :
    Tangent.Origin.Observed (Seed.product P) (p.centeredMode h) (p.tangentMode h σ)
      (p.massRow h hw σ) (p.varianceRow h hw σ) (c₀).S := by
  have he := h.safe_meas p.bound
  have hi (x : Velocity MatrixData) :
      Integrable (fun z => obs 0 (p.forwardMap h σ z x)) ((ν₀).restrict (E₀)) :=
    (obs 0).integrable_comp (p.finite_forward h hw σ x)
  constructor
  · intro a b
    exact (integrable_indicator_iff he).mpr (hi (1,a,b,0))
  · intro a b
    rw [mix_mode]
    apply (integrable_indicator_iff he).mpr
    have hu := Tangent.Match.mixed (T := p.forwardMap h σ) (μ := (ν₀).restrict (E₀))
      (c₀) (div_nonneg q.setup.bound s.startTime_pos.le)
      (fun z => h.bounded p.bound (restore W z)) (p.finite_forward h hw σ) (1,a,b,0)
    simp only [centeredMode,sub_mul]
    exact hu.sub ((hi _).const_mul _)
  · intro a b
    rw [tangentMode,integral_indicator he]
    rfl
  intro a b
  rw [mix_mode,integral_indicator he,varianceRow_eq]
  rfl

end Gauge.Shot
end Critical.Shield.Method.Vary
