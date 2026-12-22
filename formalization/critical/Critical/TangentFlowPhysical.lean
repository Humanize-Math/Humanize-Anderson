import Critical.TangentFlowContact
import Critical.TangentThirdBoard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovNextPhysicalPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovNextPhysicalPhysicalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable (h : s.Room w)

def fixedField (j : ℕ) (z : ℕ → Ω) := (h.stage j).V (restore W z)

lemma active (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) :
    Cubic.Active (Readout.reference h.data) y (h.fixedField j) := by
  have hh := s.potential_meas j w
  rw [funext (h.potential j)] at hh
  have hp := div_nonneg q.setup.bound s.startTime_pos.le
  have he := Shot.flow_active (h.contact hj hy) hh.measurable hp
    (fun z => h.bounded hj (restore W z))
  change Cubic.Active (Readout.reference h.data) (- -y) (h.fixedField j) at he
  rwa [neg_neg] at he

/-- All indices on the current arc use the same head, safety event,
kinetic variation and potential variation as the sampled measurements. -/
def records (σ : ℝ) (X : Bloc) (j : ℕ) :=
  let v := forward σ w.2.1.2.1 X
  Cubic.readings (Readout.reference h.data) (h.fixedField j) v.2.1
    (h.safe j) (fun z => h.tangentJet j z v)

theorem flow (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k) {σ : ℝ} {X : Bloc}
    {l r D' H' : ℝ} (hl : l ≤ r) (ht : Set.Icc l r ⊆ s.grid.arc j)
    (hc : ∀ t ∈ Set.Icc l r, Cubic.PieceAt ν₀ D' g H' M t (h.records σ X j t)) :
    Cubic.Smooth ν₀ (Readout.reference h.data) (h.records σ X j) D' g H' M l r :=
  Cubic.arc_smooth hl (h.safe_meas hj) (h.finite_jet hw hj (forward σ w.2.1.2.1 X))
    (fun _ hu => h.active hj (ht hu)) hc

end Room

namespace Shot
variable (p : s.Shot y) (h : s.Room w)
local notation "k₀" => s.grid.firstFace y

omit [MeasurableSpace Ω] in
private theorem equal_slots {u v : Cubic.Slot (ℕ → Ω)}
    (h₁ : u.value = v.value) (h₂ : u.tangent = v.tangent) : u = v := by
  cases u; cases v; congr

theorem records_eq (σ : ℝ) (X : Bloc) :
    h.records σ X k₀ y = (p.channels h σ).channels X := by
  let c := h.contact p.bound p.arc
  let v := forward σ w.2.1.2.1 X
  let F := fun z => h.tangentJet k₀ z v
  have he (i j : I) (z : ℕ → Ω) := flow_read c (h.safe k₀) F v.2.1 i j z
  have hv : -c.s = y := neg_neg _
  have hs (z) := c.arc_field z
  funext i j
  apply equal_slots
  · funext z
    change ⟪e i,arcPotential c.a c.b y z (e j)⟫_ℂ = ⟪e i,c.field z (e j)⟫_ℂ
    rw [← hv,hs]
  funext z
  change (Cubic.readings c.a c.b.V v.2.1 (h.safe k₀) F y i j).tangent z =
    (p.channels h σ).change i j X z
  have hx := he i j z
  rw [hv] at hx
  rw [change_apply]
  exact hx

end Shot
end Gauge
end Critical.Shield.Method.Vary
