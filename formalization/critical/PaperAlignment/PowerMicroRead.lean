import PaperAlignment.PowerMicroExpanded
import PaperAlignment.PowerMicroHistory
import PaperAlignment.PowerSmallMask

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro

open scoped ContinuousMap
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem bare_play (h : s.Room w) (j : ℕ) (u : Space Ω) :
    (h.play j j).V (h.deck j u) = (h.stage j).V u := by
  cases j with
  | zero => rfl
  | succ k =>
    exact m.same_potential W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
      s.rolling_good.2.1.1 (k+1) u k (Nat.le_succ k) (fun _ => true)

theorem alarm_event (h : s.Room w) (hL : h.data.i.length = A)
    (j : ℕ) (i : Fin (s.grid.tiles j).n) (z : ℕ → Ω) (hz : z ∈ h.alarmCell j i) :
    restore W z ∈ ((s.fixedCourse h.pos w.2.1).site j i).event := by
  have he := m.active_eq W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol
    s.rolling_good.2.1.1 j i
  change restore W z ∈ m.data W φ h.data.i s.grid j ⁻¹' _ at hz
  rw [← he] at hz
  change m.alarm s.grid h.symbol ⌊h.data.i.length⌋₊ j (h.stage j)
    ((s.grid.tiles j).center i) (restore W z)
  rw [hL]
  exact m.alarms W s.grid h.symbol s.rolling_good.2.1.1 h.source j i hz

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem expanded_mask (h : s.Room w) (hL : h.data.i.length = A)
    (hj : j < s.grid.k) (i : Fin (s.grid.tiles j).n) :
    (ν₀).real (broaden (s.potentialAt j w) (h.alarmCell j i) (s.grid.t (j+1)) (gateWidth m)) ≤
      (supply P).real ((s.fixedCourse h.pos w.2.1).site j i).relaxed := by
  obtain ⟨F,hF,hg⟩ := m.source_rebuild W φ h.data.i s.grid j
  have hn := s.potential_meas j w
  refine broaden_cost ((s.fixedCourse h.pos w.2.1).site j i) hn.measurable hF ?_ ?_ ?_
  · filter_upwards [hg] with u hu
    rw [← h.restored_read]
    have he : h.deck j (restore W (F u)) = h.deck j u := hu j le_rfl
    rw [he,h.bare_play]
    rfl
  · intro z hz
    exact ⟨restore W z,alarm_event h hL j i z hz,h.potential j z⟩
  intro u
  exact h.lower hj.le u _ (s.grid.step j hj).1 (s.grid.drift j hj).2

end Critical.Shield.Method.Vary.Gauge.Room
end
