import Critical.PivotShooting

/-! Every rounded boundary, including the first one, belongs to
the physical mesh. Choose the first face at a tied boundary. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotScheduleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


namespace Gauge
variable (s : Gauge W φ m B A)

theorem initial_radius :
    Real.sqrt (s.grid.t 0) ≤ Real.exp (-A)/2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [s.grid.start,micro,record_length,div_pow,sq (Real.exp (-A)),← Real.exp_add]
  have hb := (s.start 0).hb
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num : (0:ℝ) < 2^2)
    (by linarith only [hb] : (2:ℝ)^2 ≤ 8*(2+1+B+1))).trans ?_
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (by linarith only [Nat.lt_floor_add_one A])) (by norm_num)

theorem scheduled (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hj : j ≤ Tangent.Radii.count N A θ) :
    s.Shot (Real.log (Tangent.Radii.radius N A θ j)) := by
  obtain ⟨hl,hr⟩ := p.brackets hj
  have ha := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) p.width.le
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) p.width.le
  have ht := p.time_zero
  simp only [Tangent.Radii.phase,Nat.cast_zero,sub_zero] at ht hl hr
  have hi : s.grid.logPoint 0 ≤ Real.log (Tangent.Radii.radius N A θ j) := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    refine Real.log_le_log (Real.sqrt_pos.mpr (s.grid.pos 0))
      (s.initial_radius.trans (le_trans ?_ hl))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith only [hm,ht,Real.log_pos p.positive])
  have hs : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he : Real.log (Tangent.Radii.radius N A θ j) ≤ s.grid.logPoint s.grid.k := by
    rw [hs,Real.log_le_iff_le_exp (p.pos hj)]
    exact hr.trans (Real.exp_le_exp.mpr (by
      linarith only [ha,s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]))
  exact ⟨(s.grid.first_spec hi he).1,(s.grid.first_spec hi he).2⟩

end Gauge
end Critical.Shield.Method.Vary
