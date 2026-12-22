import Critical.RollingInclusive
import Critical.RollingGate

/-! The margin includes both faces of the incoming schedule.
When the final radius increases this gives a margin on the fixed
strip schedule through the old final radius, inclusive. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

theorem Sync.through_inclusive {b : Course (Space Ω) m}
    (h : Sync a b) (ha : y < a.r.logPoint a.r.k) (hb : y ≤ b.r.logPoint b.r.k)
    (hu : Through b P y R) : Through a P y R := by
  intro i hi x hx hxy
  obtain ⟨hi',hx',he⟩ := a.r.inclusive_arc b.r h.start hi hx (hxy.trans_lt ha) (hxy.trans hb)
  have hh : heightAt a P i x = heightAt b P i x := by
    unfold heightAt courseField
    rw [h.symbol,h.phase i he]
  rw [hh,h.input]
  exact hu i hi' x hx' hxy

theorem Gauge.to_rolling (s : Gauge W φ m B N) (v : Gauge W φ m B M) (x : State)
    (hl : N < M) (he : ⌊M⌋₊ = ⌊N⌋₊) (hy : y ≤ -β*M)
    (hu : Margin (v.sample x) P y R) : Margin (s.rolling M x) P y R := by
  rw [margin_through] at hu ⊢
  refine Sync.through_inclusive (s.rolling_sync v x hl.le he) ?_ ?_ hu
  · rw [final_radius]
    exact hy.trans_lt (mul_lt_mul_of_neg_left hl (neg_neg_of_pos q.beta))
  rw [final_radius]
  exact hy

end Critical.Shield.Method.Vary
