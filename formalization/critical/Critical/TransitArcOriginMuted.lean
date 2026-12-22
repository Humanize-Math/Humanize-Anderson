import Critical.TransitArcOriginEvent
import Critical.TransitArcOriginBudget
import Critical.TangentThermalSilent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcOriginMutedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcOriginMutedTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure SwitchJets (h : s.Room (-A,x,0)) (U V : (ℕ → Ω) → Op) (c : ℝ)
    (j : ℕ) (v : Input) (σ C : ℝ) : Prop where
  align : h.AlignedJets U V c j v
  kinetic : ‖Trajectory.Body.kinetic v.2.1‖ ≤ Real.exp (C*A)*σ
  before : Capped ν₀ 4 (h.correctedJet U c j v) (2*(Real.exp (C*A)*σ))
  after : Capped ν₀ 4 (h.correctedJet V c (j+1) v) (2*(Real.exp (C*A)*σ))

theorem muted_switch (hj : j < s.grid.k) (hr : Board.ReadySwitch s)
    (hp : h.MarkedPanel hj γ) (hq : QuietBudget β b A C γ) (hσ : 0 ≤ σ)
    (hk : h.SwitchJets U V c j v σ C) (p : Ends)
    (he : ∀ z ∉ E, z ∈ h.safe (j+1) ∧ h.Quiet (j+1) 0 p.1 z ∧ h.Quiet (j+1) 0 p.2 z) :
    let X := h.adjustedForm U c hj.le (s.grid.arc_right j) v
    let Y := h.adjustedForm V c hj (s.grid.arc_left (j+1)) v
    Capped ν₀ 4 (Eᶜ.indicator ((Y (Cubic.Warm.sample p)).tangent - (X (Cubic.Warm.sample p)).tangent))
      (σ*Real.exp (-(2*b)*A)/radiusTime (τ₀)^3) := by
  intro X Y
  obtain ⟨Z,hZ,hz⟩ := hk.before
  obtain ⟨T,hT,ht⟩ := hk.after
  let L := Real.exp (C*A)*σ
  have hl : 0 ≤ L := (norm_nonneg _).trans hk.kinetic
  let F := fun z => L+(T z+Z z)
  have hc : Bound ν₀ 4 F (5*Real.exp (C*A)*σ) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hl).le).add (hT.add hZ (by decide))
      (by decide)).mono (by unfold L; linarith)
  refine Capped.mono ?_ (hq.price hσ (Alarm.Mass.pos _) (by
    rw [jump_clock hj];exact s.grid.unit _ hj))
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hk.align,ht,hz] with z h₁ h₂ h₃
  by_cases hz' : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' hz'),norm_zero]
    positivity
  obtain ⟨hs,hx,hv⟩ := he z hz'
  rw [Set.indicator_of_mem (Set.mem_compl hz'),Pi.sub_apply]
  refine (hp.jump _ _ _ _ hr hq.beta p hx hv hs (h₁ hs)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (add_le_add hk.kinetic (add_le_add h₂ h₃)).trans (le_abs_self (F z))

end Room
end Gauge
end Critical.Shield.Method.Vary
