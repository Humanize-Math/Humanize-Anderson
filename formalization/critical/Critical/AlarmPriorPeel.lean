import Critical.AlarmPriorComplete
import Critical.ContactSeedSurvey

/-! The retained moment hierarchy derives the marked prefix
estimate at the same thresholds as the ordinary estimates. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance priorPeelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

theorem PeelControl.mixed (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) : PrefixMixed W φ q m L B J rates := by
  obtain ⟨_,u⟩ := h.prefix
  exact u.mixed hb d (fun _ hv ha => h.retained_anchors hb d hv ha)

end Critical.Shield.Method

