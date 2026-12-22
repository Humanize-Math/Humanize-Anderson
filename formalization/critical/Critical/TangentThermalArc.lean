import Critical.TangentThermalRestore
import Critical.TangentFlowSpaceAdapted

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance thermalArcSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


theorem thermal_signal (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (hB : charge₂ (ν₀) (h.heatedForm hj hy (forward σ w.2.1.2.1 X)) (radiusTime y) ≤
      radiusTime y*(C/4000257))
    (hD : let U := h.heatedForm hj hy (forward σ w.2.1.2.1 X)
          let t := radiusTime y
          2048000000*(meanWeight t (spatialValue (ν₀) U)*Cubic.Warm.amount (ν₀) U t) ≤ C/4000257)
    (hk : ∀ k, radiusTime y ≤ Cubic.weight (radiusTime y) k) :
    Cubic.ThermalVariation (Cubic.force (ν₀) (Readout.reference h.data) y (h.records σ X j y))
      (radiusTime y) (radiusTime y) (Cubic.pairCost (2048*C)) := by
  let v := forward σ w.2.1.2.1 X
  have hh := h.observation_time hj hy
  rw [show (h.contact hj hy).S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]] at hh
  have he := h.records_balanced hm σ X hj hy
  have hp := h.finite_jet hw hj v
  have hv := h.active hj hy
  have hd := residual_stencil (h.form_line hw hj hy v)
    (matrixCube_of_upper h.data.symm h.data.cube) (h.form_bands hj hy σ X) hD
  have hz := duo_force (h.form_line hw hj hy v) (h.form_bands hj hy σ X) hB hd
    (hv.sources (h.safe_meas hj) hp he) hk
  rw [show Cubic.pairCost (2048*C) = 4000257 * Cubic.pairCost (2048*(C/4000257)) by
    unfold Cubic.pairCost; ring]
  exact restore_thermal hz (Alarm.Mass.pos y) hh

variable {U : (ℕ → Ω) → Op} {c : ℝ} {p : Shot.MotionData s U}

theorem thermal_price (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (ht : p.Transports (h.contact hj hy).G)
    {F : ℝ} (hB : Valid ν₀ (h.adjustedForm U c hj hy (forward σ w.2.1.2.1 X))
      (radiusTime y) g F K)
    (ht' : 0 ≤ K) (hg : 0 ≤ g) (hf : 0 ≤ F) :
    Cubic.ThermalVariation (Cubic.force (ν₀) (Readout.reference h.data) y (h.records σ X j y))
      (radiusTime y) (radiusTime y) (Cubic.pairCost (2048*(K*g*F))) ∧
    Tiles ν₀ (h.records σ X j y) (radiusTime y) K g F := by
  obtain ⟨hc,ha,hm'⟩ :=
    (h.form_calibrated U c hw hj hy _).prices ht hB hg hf
  exact ⟨h.thermal_signal hw hm hj hy σ X ha hm'
    (fun k => Cubic.warm_small (Alarm.Mass.pos _).le k),
    h.form_cost hw hj hy σ X ht' hg hf hc⟩

end Room
end Gauge
end Critical.Shield.Method.Vary


