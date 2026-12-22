import Critical.TransitPairFibreRead
import Critical.AlarmBridgeLevel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitLevelWidthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}



variable {D' ζ V E : ℝ}

namespace Gauge
open Trajectory.Body.Link Secant.Mass
variable {D₀ T : ℝ} {w y : Record.Box} {g : Gauge W φ m.half B (scale (j+1))}

theorem in_window (hJ : 0 ≤ J) (hT : J*(2*Real.pi)^2 < T)
    (box : PairBox W φ m B J R j (w.point (j+1) 2 (by norm_num)))
    (hw : LiftPoint W φ m B R j (w.point (j+1) 2 (by norm_num)) c) :
    c ∈ Icc (low (scale (j+1)) T) (high (scale (j+1)) T) := by
  obtain ⟨hi,he,_,_,hu⟩ := massFibre_data w (by norm_num) rfl c hw.1
  have hm := (box.start c hw).1
  have ha := values (scale_pos _) _ hi
  rw [← he,← hu,ha.2.1,record_scale] at hm
  have hh := hm.trans (Link.wide hi.strength (scale_pos _) hJ hT)
  unfold low high
  exact ⟨by linarith only [(abs_lt.mp hh).1], by linarith only [(abs_lt.mp hh).2]⟩

end Gauge
end Critical.Shield.Method.Vary
