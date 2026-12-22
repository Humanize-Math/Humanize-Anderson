import PaperAlignment.ShapeSolveRecords
import Critical.TangentThermalArc

/-! Heating the shape insertion and applying a common Gaussian motion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveHeatingOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}


open Cubic (Channels readings commonGap)
open Cubic.Warm Tangent.Even
variable {K : ℝ}

def shapeHeated (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) :=
  Shot.probeRead (h.contact hj hy) (h.observation_time hj hy) (h.safe j)
    (inputJet h σ X j) (arcDirectionAt σ w.2.1.2.1 X).2.1

include hw in
theorem shape_line (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) :
    Cubic.Warm.Line ν₀ (shapeHeated h hj hy σ X) := by
  have hh := (F.pinned r₀).potential_meas j w
  rw [funext (h.potential j)] at hh
  exact Shot.probeRead_line (h.contact hj hy) (h.observation_time hj hy) hh
    (div_nonneg q.setup.bound (F.pinned r₀).startTime_pos.le) (fun z => h.bounded hj (restore W z))
    (h.safe_meas hj) (finite_inputJet h hw hj σ X) _

theorem shape_bands (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) :
    bands (shapeHeated h hj hy σ X) = slots (radiusTime y) (shapeRecords h σ X j y) := by
  let c := h.contact hj hy
  let v := arcDirectionAt σ w.2.1.2.1 X
  change Shot.heatedSlots c (h.observation_time hj hy) (h.safe j) (inputJet h σ X j) v.2.1 = _
  rw [Shot.heated_eq,show -c.s = y from neg_neg _,
      show c.S = radiusTime y by
        change Real.exp (- -y)^2 = Real.exp y^2
        rw [neg_neg]]
  rfl

variable (U : (ℕ → Ω) → Op) (c : ℝ)
def shapeAdjusted (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) :=
  Shot.adjustedProbe (h.contact hj hy) (h.observation_time hj hy) (h.safe j)
    (inputJet h σ X j) U (arcDirectionAt σ w.2.1.2.1 X).2.1 c

include hw in
theorem shape_calibrated (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc) :
    Shot.MotionData.AtProbes P U (h.contact hj hy).G c
      (shapeHeated h hj hy σ X) (shapeAdjusted h U c hj hy σ X) :=
  fun l => Shot.probe_change _ _ _ _ U (arcDirectionAt σ w.2.1.2.1 X).2.1 c l
    ((shape_line h hw hj hy σ X).evaluate l)

variable {U c} {p' : Shot.MotionData (F.pinned r₀) U}
include hw in
theorem thermal_shape (hm : MovingProbes m)
    (hj : j ≤ F.grid.k) (hy : y ∈ F.grid.arc j) (σ : ℝ) (X : Bloc)
    (ht : p'.Transports (h.contact hj hy).G)
    (hB : Valid ν₀ (shapeAdjusted h U c hj hy σ X) (radiusTime y) g H K)
    (ht' : 0 ≤ K) (hg : 0 ≤ g) (hf : 0 ≤ H) :
    Cubic.ThermalVariation (Cubic.force (ν₀) (Readout.reference h.data) y
      (shapeRecords h σ X j y)) (radiusTime y) (radiusTime y) (Cubic.pairCost (2048*(K*g*H))) ∧
    Tiles ν₀ (shapeRecords h σ X j y) (radiusTime y) K g H := by
  obtain ⟨hc,ha,hm'⟩ := (shape_calibrated h hw U c hj hy σ X).prices ht hB hg hf
  have hl := shape_line h hw hj hy σ X
  have he := shape_bands h hj hy σ X
  have hb := hc.pieces hl (Alarm.Mass.pos y) ht' hg hf
  rw [he] at hb
  refine ⟨?_,hb⟩
  have hh := h.observation_time hj hy
  rw [show (h.contact hj hy).S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2;rw [neg_neg]] at hh
  have hd := residual_stencil hl (matrixCube_of_upper h.data.symm h.data.cube) he hm'
  have hz := duo_force hl he ha hd
    ((h.active hj hy).sources (h.safe_meas hj) (finite_inputJet h hw hj σ X)
      (balanced_shape h hm hj hy σ X))
    (fun k => Cubic.warm_small (Alarm.Mass.pos _).le k)
  rw [show Cubic.pairCost (2048*(K*g*H)) =
      4000257 * Cubic.pairCost (2048*(K*g*H/4000257)) by unfold Cubic.pairCost; ring]
  exact restore_thermal hz (Alarm.Mass.pos y) hh

end ShapeGauges
end Critical.Shield.Method.Vary
