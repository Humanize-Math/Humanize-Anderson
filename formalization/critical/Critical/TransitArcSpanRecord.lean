import Critical.TransitArcSpanCold
import Critical.RadialInterior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSpanRecordInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {x : State}
open Scan

theorem span_start (s : Gauge W φ m B A) (hy : -A+Real.log 32/2 ≤ y) :
    (s.sample x).r.logPoint 0 ≤ y-Real.log 32/2 := by
  have hb : Real.log (Real.sqrt (s.grid.t 0)) ≤ Real.log (Real.exp (-A)/2) :=
    Real.log_le_log (Real.sqrt_pos.mpr (s.grid.pos 0)) s.initial_radius
  have h₀ : (s.sample x).r.logPoint 0 ≤ Real.log (Real.exp (-A)/2) := by
    rw [Mesh.logPoint,Nat.zero_min]
    exact hb
  refine h₀.trans ?_
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
  linarith only [hy,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem span_strict (p : s.Shot y) (hy : y < -β*A) :
    s.grid.firstFace y < s.grid.k := by
  refine lt_of_le_of_ne p.bound (fun he => ?_)
  have ha := p.arc
  rw [he,s.grid.last_arc,mem_singleton_iff] at ha
  have ht : s.grid.logPoint s.grid.k = -β*A := by
    rw [Mesh.logPoint,min_self,s.grid.stop,Real.sqrt_eq_rpow,← Real.exp_mul,Real.log_exp]
    ring
  exact hy.ne (ha.trans ht)

theorem span_before (g : Gauge W φ m B A) (hx : Trajectory.Body.Safe β J A x)
    (hi : MeanPath.Interior (g.sample x) P R C) (hj : j ≤ (g.sample x).r.k)
    (hr : 5*R ≤ rates.height φ β J) :
    PointCut.BeforeRecord W φ m B J rates (g.sample x) j := by
  refine ⟨g.valid hx,fun k hk => hi.trusted k (hk.trans_le hj),?_⟩
  intro i h t ht
  exact (hi.bound i (h.le.trans hj) t ht).trans_le
    (mul_le_mul_of_nonneg_right hr (g.sample x).i.variance_pos.le)

theorem span_sync (g : Gauge W φ m B A) (x : State) {M : ℝ} (he : M = A) :
    ∃ v : Gauge W φ m B M, v.sample x = g.sample x := by
  subst M
  exact ⟨g,rfl⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
