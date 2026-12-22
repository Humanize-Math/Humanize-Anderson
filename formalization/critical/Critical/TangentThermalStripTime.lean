import Critical.TangentThermalVeil
import Critical.TangentThermalDelivery
import Critical.TangentThermalStripCost
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalStripTimeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

variable {i l : ℕ}

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem interval_strip (h : Regime C N θ) (hj : i+2 ≤ endIndex)
    (hθ : θ ≤ 1/5000000000) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hu : t ∈ Icc (rtime (i+1)) (rtime (i+2))) :
    Room.Strip (s:=s) (indices i) l := by
  intro k hk hk'
  have hi : i ≤ endIndex := by omega
  have hw : rtime i ≤ s.grid.logPoint (k+1) :=
    (s.scheduled d.fit d.small hi).arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hk))
  have hb : (d.site hi).S ≤ s.grid.t (k+1) := by
    have hh : RealAxis.HeatSymbol.time (-(rtime i)) ≤
        RealAxis.HeatSymbol.time (-(s.grid.logPoint (k+1))) := by
      rw [RealAxis.HeatSymbol.time,RealAxis.HeatSymbol.time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hw) 2
    rw [s.grid.logPoint_time,min_eq_left (show k+1 ≤ s.grid.k by omega)] at hh
    exact hh
  have hr := (div_le_iff₀ (d.site hi).positive).mp (d.double_step h hj hu).2
  have hn := zero_lt_one.trans d.fit.positive
  have he : (N^θ)^8 ≤ A^1 := by
    rw [←Real.rpow_mul_natCast hn.le,pow_one]
    refine (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le
      (show θ*↑(8:ℕ) ≤ 1 by push_cast; linarith)).trans ?_
    rw [Real.rpow_one]
    exact d.fit.low
  have hv : s.grid.t l ≤ radiusTime t := by
    have hw' := (s.grid.onArc hl ht).before
    change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hw'
    rw [RealAxis.HeatSymbol.time,neg_neg] at hw'
    exact hw'
  exact hv.trans (hr.trans (mul_le_mul he hb (d.site hi).positive.le
    (pow_nonneg s.pos.le _)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem few_pulses (hj : j < endIndex) (ha : d.Pulses) (hl : l ≤ indices (j+1))
    (hk : ∀ {i : ℝ}, 0 ≤ i → i ≤ q.setup.loss.K*A →
      i*((2*(A^(1+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      i*((2*(A^(1+2:ℕ)+2)+1)^4*Real.exp (-(1/50)*A)) +
      Real.exp (-(1/50)*A) ≤ Real.exp (-(1/100)*A)) :
    (h₀).Few l 1 (Real.exp (-(1/100)*A)) := by
  have hb : l ≤ s.grid.k := hl.trans (s.scheduled d.fit d.small hj).bound
  have hf : (h₀).Activation l (Real.exp (-(1/50)*A)) :=
    fun i hi => ha hj i (hi.trans_le hl)
  refine (h₀).few hb hf (Real.exp_pos _).le 1 ?_
  rw [two_mul]
  exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans
    (hk (Nat.cast_nonneg _) ((Nat.cast_le.mpr hb).trans s.grid.count))

end Board
end Gauge
end Critical.Shield.Method.Vary
