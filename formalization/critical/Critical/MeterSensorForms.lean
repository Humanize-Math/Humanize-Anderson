import Critical.TransitEndForm
import Critical.MeterEnergy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorFormsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w v : Input} {t : ℝ} {j : ℕ}


local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

/-- Only the physical kinetic operator and the potential enter a derivative
of the decision. The reference correction is constant throughout the room. -/
theorem sensor_split (v : Input) (D : UnitTorusOperator) :
    Screen.form (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype) =
      fun f => Screen.form (kineticJet v.2.1) f + Local.quad D (f:UnitTorusL2) := by
  ext f
  change (⟪kineticJet v.2.1 f + D (f:UnitTorusL2),(f:UnitTorusL2)⟫_ℂ).re = _
  rw [inner_add_left,Complex.add_re]
  rfl

theorem sensor_zero (f : UnitTorusDomain) :
    Screen.form (kineticJet 0) f = 0 := by
  have he : kineticJet 0 f = 0 := norm_le_zero_iff.mp
    ((kineticJet_bound 0 f).trans (by simp))
  simp [Screen.form,he]

theorem Room.sensor_relative (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (v : Input) (D : UnitTorusOperator) :
    let t := s.grid.t (j+1)
    Local.RelativeInsertion (decisionMatrix) (h.layer j z) t (kineticJet v.2.1 + D.toLinearMap.comp UnitTorusDomain.subtype)
      (formPrice t (10*q.setup.δ) (q.setup.potential/s.startTime) v D) := by
  intro t u
  let E := Local.energy (decisionMatrix) (h.layer j z) t u
  let f := (u:UnitTorusL2)
  let δ := 10*q.setup.δ
  let M := q.setup.potential/s.startTime
  have ht : 0 < t := s.grid.pos _
  have hd : 0 < δ := mul_pos (by norm_num) q.setup.pos
  have hm : 0 ≤ M := div_nonneg q.setup.bound s.startTime_pos.le
  have hL : δ/t * ‖f‖^2 ≤ E := h.decision_gap hj z u
  have hn : ‖f‖^2 ≤ t/δ * E :=
    (le_of_eq (show ‖f‖^2 = t/δ*(δ/t*‖f‖^2) by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left hL (by positivity))
  have hp := (Local.quad_bound ((h.stage j).V (restore W z)) f).trans
    (mul_le_mul (h.bounded hj.le _) hn (sq_nonneg _) hm)
  have he : VaryMatrix.kinetic h.cube t u ≤ (1+M*(t/δ))*E := by
    have ho : Frozen.Above h.symbol (decisionMatrix) := by
      rw [← h.decision_pick]
      exact Frozen.above _ _ _
    have he₀ : Local.energy h.symbol (h.layer j z) t u ≤ E := ho.level ht _ _
    have heq : Local.energy h.symbol (h.layer j z) t u = _ := VaryMatrix.split (restore W z) h.cube (h.kinetic_stage j) t u
    rw [add_mul,one_mul,mul_assoc M]
    have hr : -M*(t/δ*E) ≤ Local.quad ((h.stage j).V (restore W z)) f := by
      rw [neg_mul]
      exact (abs_le.mp hp).1
    change Local.energy h.symbol (h.layer j z) t u = VaryMatrix.kinetic h.cube t u + Local.quad ((h.stage j).V (restore W z)) f at heq
    linarith only [hr,heq,he₀]
  have hB : ‖D‖ ≤ 128*‖kinetic v.2.1‖/t + ‖D‖ :=
    le_add_of_nonneg_left (by positivity)
  change |(⟪kineticJet v.2.1 u + D f,f⟫_ℂ).re| ≤ formPrice t δ M v D * E
  rw [inner_add_left,Complex.add_re,formPrice,add_mul,mul_assoc (8*‖kinetic v.2.1‖),
    mul_assoc (128*‖kinetic v.2.1‖/t+‖D‖)]
  exact (abs_add_le _ _).trans (add_le_add ((kinetic_relative h.cube ht v.2.1 u).trans
    (mul_le_mul_of_nonneg_left he (by positivity))) ((Local.quad_bound _ f).trans
    (mul_le_mul hB hn (sq_nonneg _) (by positivity))))

end Gauge
end Critical.Shield.Method.Vary
