import Critical.TangentThermalVariation
import Critical.TangentFlowSpaceHeating
import Critical.TangentFlowSpaceShifted
import Critical.TangentFlowSpaceSensor
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpaceAdaptedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpaceAdaptedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 780000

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm Tangent.Even
variable (h : s.Room w)


variable (U : (ℕ → Ω) → Op) (c : ℝ)

def adjustedForm (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) :=
  Shot.adjustedProbe (h.contact hj hy) (h.observation_time hj hy) (h.safe j)
    (fun z => h.tangentJet j z v) U v.2.1 c

theorem form_calibrated (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (v : Input) :
    Shot.MotionData.AtProbes P U (h.contact hj hy).G c
      (h.heatedForm hj hy v) (h.adjustedForm U c hj hy v) :=
  fun l => Shot.probe_change _ _ _ _ U v.2.1 c l ((h.form_line hw hj hy v).evaluate l)

variable {U c} {p : Shot.MotionData s U}

/-- With one common noise velocity, both the two exterior columns and the
    spatial moments may be estimated in the calibrated direction. -/
theorem calibrated_price (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (ht : p.Transports (h.contact hj hy).G)
    (hs : ∀ᵐ z ∂ν₀, ∀ x y : H, ⟪U z x,y⟫_ℂ = ⟪x,U z y⟫_ℂ)
    {F : ℝ} (hL : h.translatedTests U c hj hy (forward σ w.2.1.2.1 X) g F L)
    (hl : L^2*g*F ≤ K*g*F/4000257)
    (hB : Valid ν₀ (h.adjustedForm U c hj hy (forward σ w.2.1.2.1 X))
      (radiusTime y) g F K)
    (ht' : 0 ≤ K) (hg : 0 ≤ g) (hf : 0 ≤ F) :
    Cubic.ThermalVariation (Cubic.force (ν₀) (Readout.reference h.data) y (h.records σ X j y))
      (radiusTime y) (radiusTime y) (Cubic.pairCost (2048*(K*g*F))) ∧
    Tiles ν₀ (h.records σ X j y) (radiusTime y) K g F := by
  obtain ⟨hc,ha,hm'⟩ :=
    (h.form_calibrated U c hw hj hy _).prices ht hB hg hf
  exact ⟨(h.translated_signal hw hm hj hy σ X ht hs hL hl ha hm'
    (fun k => Cubic.warm_small (Alarm.Mass.pos _).le k)).thermal (Alarm.Mass.pos _).le,
    h.form_cost hw hj hy σ X ht' hg hf hc⟩

end Room
end Gauge
end Critical.Shield.Method.Vary


