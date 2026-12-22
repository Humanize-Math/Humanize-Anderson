import Critical.TangentFlowPulseStill
import Critical.TangentFlowPulseOrdinary
import Critical.TangentFlowPulseSparse
import Critical.TangentFlowPulseLimit

/-! Fourth moment for a single physical insertion. The same exceptional
event works for every second endpoint of the heated kernel. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



open Cubic.Warm

theorem insert_price (q : Plan β) :
    ∀ᶠ A in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j+1 < s.grid.k), 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
      h.Activation (j+1) (Real.exp (-β*A)) →
    ∀ {N g : ℝ}, 1 ≤ N → N ≤ A → 1 ≤ g*A →
    ∀ {y : ℝ}, y = s.grid.logPoint (j+1) →
    ∀ (hy : y ∈ s.grid.arc j) (hy' : y ∈ s.grid.arc (j+1))
      (p : Ends) (U V : (ℕ → Ω) → Op) (a : ℝ) (v : Input),
      let X := (h.adjustedForm U a (Nat.lt_of_succ_lt hj).le hy v (Cubic.Warm.sample p)).value
      let Y := (h.adjustedForm V a hj.le hy' v (Cubic.Warm.sample p)).value
      Bound (Seed.product P : Measure (ℕ → Ω)) 4 (Y-X)
        ((insertionRate N*g^2*g/(radiusTime y)^3)/2) := by
  obtain ⟨C,c,_,hc,h₀⟩ := quiet_edge_cut q
  filter_upwards [quiet_limit hc q.beta C q.setup.loss.K] with A he
  intro Ω _ P W φ B m s w h j hj hπ ha N g hn hl hg y heq hy hy' p U V a v X Y
  let x := p.1
  let b := p.2
  let r := Nat.lt_of_succ_lt hj
  let ht : 0 < radiusTime y/32 := by have := Alarm.Mass.pos y; positivity
  have hX : X = fun u => physicalHeatSmoothedKernel ht
      ((h.contact r.le hy).field u) (x,b) :=
    funext (h.pulse_read r.le hy U a v (x,b))
  have hY : Y = fun u => physicalHeatSmoothedKernel ht
      ((h.contact hj.le hy').field u) (x,b) :=
    funext (h.pulse_read hj.le hy' V a v (x,b))
  have hme : Measurable (Y-X) := by
    rw [hX,hY]
    exact (Arc.meas_kernel (h.contact hj.le hy').field_meas ht x b).sub
      (Arc.meas_kernel (h.contact r.le hy).field_meas ht x b)
  obtain ⟨E,hE,hp,hu⟩ := h.quiet_ball hj.le ha (Real.exp_pos _).le 0 x
  have hk := (Nat.cast_le.mpr hj.le).trans s.grid.count
  have hcost := he hn hl hg (by positivity) hk hp
  have ha' := s.pos
  have hg' := nonneg_of_mul_nonneg_left (zero_le_one.trans hg) ha'
  refine rare_scaled (s:=radiusTime y) (a:=Real.exp (-(c*A^2))) (C:=C) (Alarm.Mass.pos y) hE hme ?_
    (by unfold insertionRate; positivity) hcost
  intro z
  have hz := h₀ h hj hπ heq hy hy' x b z
  rw [hX,hY,Pi.sub_apply]
  exact ⟨hz.1,fun h => hz.2 (hu z h)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

