import Critical.TangentFlowWarmContact
import Critical.TangentFlowWarmJump

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalWarmShotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalWarmShotTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings)
open Cubic.Warm
variable (h : s.Room w)
local notation "τ₀" => s.grid.logPoint (j+1)

theorem observation_time (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    (h.contact hj hy).S ≤ 1 :=
  (s.grid.onArc hj hy).short.trans (Real.exp_le_one_iff.mpr
    (by linarith only [mul_pos q.beta s.pos] : -2*β*A ≤ 0))

def heatedForm (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) :=
  Shot.probeRead (h.contact hj hy) (h.observation_time hj hy) (h.safe j)
    (fun z => h.tangentJet j z v) v.2.1

theorem form_line (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (v : Input) :
    Cubic.Warm.Line ν₀ (h.heatedForm hj hy v) := by
  have hh := s.potential_meas j w
  rw [funext (h.potential j)] at hh
  exact Shot.probeRead_line (h.contact hj hy) (h.observation_time hj hy) hh
    (div_nonneg q.setup.bound s.startTime_pos.le) (fun z => h.bounded hj (restore W z))
    (h.safe_meas hj) (h.finite_jet hw hj v) v.2.1

theorem form_bands (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc) :
    bands (h.heatedForm hj hy (forward σ w.2.1.2.1 X)) =
      slots (radiusTime y) (h.records σ X j y) := by
  let c := h.contact hj hy
  let v := forward σ w.2.1.2.1 X
  change Shot.heatedSlots c (h.observation_time hj hy) (h.safe j)
    (fun z => h.tangentJet j z v) v.2.1 = _
  rw [Shot.heated_eq,show -c.s = y from neg_neg _,
      show c.S = radiusTime y by
        change Real.exp (- -y)^2 = Real.exp y^2
        rw [neg_neg]]
  rfl

theorem form_cost (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hh : 0 ≤ L)
    (hc : Costs ν₀ (h.heatedForm hj hy (forward σ w.2.1.2.1 X)) (radiusTime y) K g L) :
    Tiles ν₀ (h.records σ X j y) (radiusTime y) K g L := by
  have he := hc.pieces (h.form_line hw hj hy _) (Alarm.Mass.pos y) hk hg hh
  rw [h.form_bands] at he
  exact he

end Room
end Gauge
end Critical.Shield.Method.Vary
