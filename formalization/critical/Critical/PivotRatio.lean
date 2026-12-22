import Critical.PivotRoom
import Critical.AlarmBridgeTest

/-! Continuity of normalized height on the full finite-dimensional
set of physical parameters and one closed time arc. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotReadInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
variable {n : ℕ} {C : ℝ} {r : Rules}

namespace Gauge

def Plate (β J A : ℝ) : Set Input :=
  {w | A ≤ -w.1 ∧ -w.1 ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (-w.1) w.2.1}

variable (s : Gauge W φ m B A)

def ratioAt (w : Input) (j : ℕ) (t : ℝ) :=
  let b := s.rolling (-w.1) w.2.1
  |heightAt b P j t| / b.i.variance

theorem ratio_le (w : Input) (j : ℕ) (t r : ℝ) :
    s.ratioAt w j t ≤ r ↔
      |heightAt (s.rolling (-w.1) w.2.1) P j t| ≤ r*(s.rolling (-w.1) w.2.1).i.variance :=
  div_le_iff₀ (s.rolling (-w.1) w.2.1).i.variance_pos

theorem ratio_joint (J : ℝ) (hj : j ≤ s.grid.k) :
    ContinuousOn (fun p : Input × ℝ => s.ratioAt p.1 j p.2)
      (Plate β J A ×ˢ s.grid.arc j) := by
  have hh : ContinuousOn (fun p : Input × ℝ =>
      heightAt (s.rolling (-p.1.1) p.1.2.1) P j p.2) (Plate β J A ×ˢ s.grid.arc j) := by
    refine real_curve_test ?_
    intro T f hf hT
    exact s.rolling_joint (fun t => -(f t).1) (fun t => (f t).2.1) hf.fst.neg hf.snd.fst
      (fun _ ht => (hT ht).1) (fun _ ht => (hT ht).2.1) (fun _ ht => (hT ht).2.2) hj
  have hv : ContinuousOn (fun p : Input × ℝ => (s.rolling (-p.1.1) p.1.2.1).i.variance)
      (Plate β J A ×ˢ s.grid.arc j) := by
    refine (show Continuous (fun p : Input × ℝ => p.1.2.1.2.1^2) by fun_prop).continuousOn.congr ?_
    intro p hp
    have hl := hp.1.1
    dsimp only
    rw [← s.fixed_rolling hl]
    exact congrArg (·^2) (values (s.pos.trans_le hl) p.1.2.1 hp.1.2.2.toInside).2.1
  exact hh.abs.div hv (fun p _ => (s.rolling (-p.1.1) p.1.2.1).i.variance_pos.ne')

end Gauge
end Critical.Shield.Method.Vary
