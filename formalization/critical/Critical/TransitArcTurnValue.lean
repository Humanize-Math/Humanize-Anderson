import Critical.TangentFlowPulseInsert
import Critical.TransitArcTurnCross
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnValueInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def QuietValue (s : Gauge W φ m B A) (b : ℝ) :=
  ∀ {w : Input} (h : s.Room w)
    {j : ℕ} (hj : j+1 < s.grid.k), 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
  ∀ {y : ℝ}, y = s.grid.logPoint (j+1) →
  ∀ (hy : y ∈ s.grid.arc j) (hy' : y ∈ s.grid.arc (j+1))
    (p : Ends) (U V : (ℕ → Ω) → Op) (a : ℝ) (v : Input)
    {E : Set (ℕ → Ω)}, (∀ z ∉ E, h.Quiet (j+1) 0 p.1 z) →
    let X := (h.adjustedForm U a (Nat.lt_of_succ_lt hj).le hy v (Cubic.Warm.sample p)).value
    let Y := (h.adjustedForm V a hj.le hy' v (Cubic.Warm.sample p)).value
    Capped ν₀ 4 (Eᶜ.indicator (Y-X)) (Real.exp (-(2*(2*b))*A)/radiusTime y^3)

theorem quiet_values (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b : ℝ) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, QuietValue s b := by
  obtain ⟨C,c,_,hc,h₀⟩ := quiet_edge_cut q
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    eventually_ge_atTop ((1+4*b)/c)] with A ha hC hA s w h j hj hπ y heq hy hy' p U V a v E hE X Y
  have hh : C*Real.exp (-(c*A^2)) ≤ Real.exp (-(2*(2*b))*A) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (hC.trans (by linarith only [Real.add_one_le_exp A] : A ≤ Real.exp A)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hA) (zero_le_one.trans ha)]
  have hs := Alarm.Mass.pos y
  let L := Real.exp (-(2*(2*b))*A)/radiusTime y^3
  have hp : 0 ≤ L := by unfold L; positivity
  refine (Bound.constant (μ:=ν₀) (x:=L) (p:=4) (Real.norm_of_nonneg hp).le).capped.major ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg hp]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' hz),norm_zero]
    exact hp
  rw [Set.indicator_of_mem (Set.mem_compl hz),Pi.sub_apply]
  unfold Y X L
  rw [h.pulse_read,h.pulse_read,le_div_iff₀ (by positivity),mul_comm]
  exact ((h₀ h hj hπ heq hy hy' p.1 p.2 z).2 (hE z hz)).trans hh

end Room
end Gauge
end Critical.Shield.Method.Vary
