import Critical.TangentThermalVariation
import Critical.TangentFlowSpaceColumns
import Critical.TangentFlowWarmRoomKernel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalSpaceRoomInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalSpaceRoomTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
open Cubic (Channels readings commonGap)
open Cubic.Warm Tangent.Even
variable (h : s.Room w)

def washedSize (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (v : Input) (C : ℝ) : Prop :=
  let c := h.contact hj hy
  let R := fun z => h.tangentJet j z v
  ∀ k : I, ∃ d r : ℝ,
    Bound (ν₀) 2 (fun z => wash y (Shot.ordinaryColumn c z k)) d ∧
    Bound (ν₀) 2 (fun z => wash y (Shot.movingColumn c z (h.safe j) v.2.1 R k)) r ∧
    radiusTime y^2*(d*r) ≤ C

theorem washed_columns (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (hc : h.washedSize hj hy (forward σ w.2.1.2.1 X) C) :
    WashedPrice (ν₀) (h.records σ X j y) y C := by
  let c := h.contact hj hy
  let v := forward σ w.2.1.2.1 X
  intro k
  obtain ⟨d,r,h₀,h₁,hb⟩ := hc k
  have hh := response_cross h₀ h₁
  refine ⟨fun z => Shot.ordinaryColumn c z k,
    fun z => Shot.movingColumn c z (h.safe j) v.2.1 (fun z => h.tangentJet j z v) k,?_,hh.1,(mul_le_mul_of_nonneg_left hh.2 (sq_nonneg _)).trans hb⟩
  filter_upwards [(ae_restrict_iff' (h.safe_meas hj)).mp (h.tangent_symm hw hj v)] with z hz
  have he := Shot.columns c z (h.safe j) v.2.1 (fun z => h.tangentJet j z v)
    (h.observation_time hj hy) hz k
  rw [show -c.s = y from neg_neg _,show c.S = radiusTime y by
    change Real.exp (- -y)^2 = Real.exp y^2
    rw [neg_neg]] at he
  exact he


theorem washed_signal (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hm : MovingProbes m)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (σ : ℝ) (X : Bloc)
    (hL : h.washedSize hj hy (forward σ w.2.1.2.1 X) (C/4000257))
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
  exact (washed_force (h.form_line hw hj hy v) (h.form_bands hj hy σ X) hB hd
    (h.washed_columns hw hj hy σ X hL) he
    (hv.admissible (h.safe_meas hj) hp)
    (hv.sources (h.safe_meas hj) hp he) hk hh).thermal (Alarm.Mass.pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary


