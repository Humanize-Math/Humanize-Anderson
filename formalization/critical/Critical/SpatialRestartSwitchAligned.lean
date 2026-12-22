import Critical.SpatialRestartSwitchSplit
import Critical.SpatialRestartSwitchValue
import Critical.SpatialRestartSwitchSurface
import Critical.TransitArcScalarCompensation
import Critical.TransitArcJetGap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnAlignedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcTurnAlignedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 800000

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


include hw in
theorem aligned_turn (hj : j < s.grid.k) (hr : Board.ReadySwitch s)
    (hp : h.MarkedPanel hj γ) (hq : QuietBudget β b A C γ) (hq₀ : QuietBudget β b A 0 γ)
    (hσ : 0 ≤ σ) (ht : 0 ≤ b*A)
    (hs : h.QuietSwitch j b) (hm : h.MatchedSwitch hj v σ b C)
    (ht₀ : ∀ p : Ends, Bound ν₀ 8
      ((h.heatedForm hj.le (s.grid.arc_right j) v) (Cubic.Warm.sample p)).value (1/radiusTime (τ₀)^3))
    (ht₁ : ∀ p : Ends, Bound ν₀ 8
      ((h.heatedForm hj (s.grid.arc_left (j+1)) v) (Cubic.Warm.sample p)).value (1/radiusTime (τ₀)^3)) :
    MatchedPair ν₀ (h.heatedForm hj (s.grid.arc_left (j+1)) v)
      (h.heatedForm hj.le (s.grid.arc_right j) v) (radiusTime (τ₀)) (b*A) σ := by
  obtain ⟨U,V,d₀,d₁,c,h₁,h₂,hu,hw'⟩ := hm
  let X := h.adjustedForm U c hj.le (s.grid.arc_right j) v
  let Y := h.adjustedForm V c hj (s.grid.arc_left (j+1)) v
  have ha := h.form_calibrated U c hw hj.le (s.grid.arc_right j) v
  have hb := h.form_calibrated V c hw hj (s.grid.arc_left (j+1)) v
  refine ⟨fun p => Y (Cubic.Warm.sample p),fun p => X (Cubic.Warm.sample p),?_,
    fun _ => (hb _).value,fun _ => (ha _).value,?_⟩
  · intro p
    obtain ⟨E,hm,he,ha'⟩ := hs p
    have hu₀ := ht₀ p
    have hu₁ := ht₁ p
    rw [(ha _).value] at hu₀
    rw [(hb _).value] at hu₁
    rw [show -(8*b)*A = -(8*(b*A)) by ring] at he
    refine separated_switch (Alarm.Mass.pos _) hσ ht hm he hu₁ hu₀
      ((hb _).correct h₂).1.finite ((ha _).correct h₁).1.finite
      (hw'.after p) (hw'.before p) ?_ ?_
    · intro z hz
      rw [show -(2*(b*A)) = -(2*b)*A by ring]
      exact h.ordinary_mute hr hp hq₀ U V c v p (ha' z hz).2.2
    rw [show -(2*(b*A)) = -(2*b)*A by ring]
    exact h.muted_switch hj hr hp hq hσ hu p ha'
  · intro α _ _ z
    exact ⟨Shot.MotionData.Compensated.linear
      (fun i => hb (Cubic.Warm.sample (z i))) h₂,Shot.MotionData.Compensated.linear
      (fun i => ha (Cubic.Warm.sample (z i))) h₁⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

