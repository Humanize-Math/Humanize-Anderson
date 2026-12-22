import Critical.MeterCompensation
import Critical.MeterRules

/-! Local classification of trajectory velocities by the physical
derivative and admissible compensation on each active site. -/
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

open Trajectory (Rules stateBox activeStrip velocities direction)
open Trajectory.Chart (moveCost)
variable {r : Rules}

def HasBalances (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      d ∈ (r.tests N n).good u ∧
      ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 →
        Site W φ m B J R N L n u → ∀ p : g.Shot (-β*L), p.Balanced u (direction d) (cost r N)

theorem observe_balanced (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ r : Rules, HasBalances W φ m B J R N r →
      (observe W φ m B J R r).Local N ∧ ObservesMean W φ m B J R N (observe W φ m B J R r) := by
  filter_upwards [Gauge.rooms W φ m B J R,meter_regular W φ m B J R] with N hn hl
  intro r h
  refine ⟨observe_local.mpr ?_,?_⟩
  · intro n h₁ w h₂
    obtain ⟨d,hd,h₃⟩ := h n h₁ w h₂
    refine ⟨d,hd,?_⟩
    filter_upwards [h₃] with u hu
    refine ⟨hu.1,?_⟩
    intro L A g he ha hw hs
    obtain ⟨hj,hy⟩ := g.meter_index (hw.trans hs.top) (by linarith only [ha,hs.short])
    let p : g.Shot (-β*L) := ⟨hj,hy⟩
    exact p.local_ray (hn g he ha u hw hs) (hu.2 g he ha hw hs p)
  exact ⟨fun _ => Set.Subset.rfl,fun n => ⟨r.tests N n,rfl⟩,hl⟩

end Critical.Shield.Method.Vary
