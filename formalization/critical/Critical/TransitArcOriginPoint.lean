import Critical.TransitArcOriginMuted
import Critical.TransitArcOriginFee

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginPointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcOriginPointTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)


open Tangent.Even
variable {U V : (ℕ → Ω) → Op} {c γ : ℝ}


variable {d₀ : Shot.MotionData s U} {d₁ : Shot.MotionData s V}

structure SwitchSamples (h : s.Room (-A,x,0)) (hj : j < s.grid.k)
    (U V : (ℕ → Ω) → Op) (c : ℝ) (v : Input) (σ b : ℝ) : Prop where
  before : ∀ p : Ends, Capped ν₀ 4
    ((h.adjustedForm U c hj.le (s.grid.arc_right j) v) (Cubic.Warm.sample p)).tangent
    (σ*Real.exp (b*A)/radiusTime (τ₀)^3)
  after : ∀ p : Ends, Capped ν₀ 4
    ((h.adjustedForm V c hj (s.grid.arc_left (j+1)) v) (Cubic.Warm.sample p)).tangent
    (σ*Real.exp (b*A)/radiusTime (τ₀)^3)

include hw in
theorem switch_point (hj : j < s.grid.k) (hr : Board.ReadySwitch s)
    (hp : h.MarkedPanel hj γ) (hq : QuietBudget β b A C γ) (hσ : 0 ≤ σ)
    (hs : h.QuietSwitch j b) (hk : h.SwitchJets U V c j v σ C)
    (h₁ : d₀.Transports (h.contact hj.le (s.grid.arc_right j)).G)
    (h₂ : d₁.Transports (h.contact hj (s.grid.arc_left (j+1))).G)
    (ht : h.SwitchSamples hj U V c v σ b) (p : Ends) :
    let X := h.adjustedForm U c hj.le (s.grid.arc_right j) v
    let Y := h.adjustedForm V c hj (s.grid.arc_left (j+1)) v
    ‖spatialMean ν₀ Y p - spatialMean ν₀ X p‖ ≤ σ*Real.exp (-b*A)/radiusTime (τ₀)^3 := by
  intro X Y
  obtain ⟨E,hm,he,ha⟩ := hs p
  have hx := ((h.form_calibrated U c hw hj.le (s.grid.arc_right j) v
    (Cubic.Warm.sample p)).correct h₁).1.finite
  have hy := ((h.form_calibrated V c hw hj (s.grid.arc_left (j+1)) v
    (Cubic.Warm.sample p)).correct h₂).1.finite
  exact sparse_price (Alarm.Mass.pos _) hσ hq.grow hm he hx hy (ht.before p) (ht.after p)
    (h.muted_switch hj hr hp hq hσ hk p ha)

end Room
end Gauge
end Critical.Shield.Method.Vary
