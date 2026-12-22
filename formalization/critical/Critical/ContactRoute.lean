import Critical.ContactAlarms
import Critical.JointMomentPaths
import Critical.ContactResult

/-! The two-point comparison and the near-critical activation estimate
come from the same raw physical observations. The sharp Sobolev
inequality is a separate external input. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

namespace Trajectory.Chart
open FirstContact


open Shield

def MeasuredPaths (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
    q.AlarmLimits φ W u s m B ∧ q.MomentPaths φ W u d B s m mesh align

variable {φ W u}

theorem MeasuredPaths.measurements {q : Chart} {d : LocalPlan (q.rate/2)}
    (h : q.MeasuredPaths φ W u d) (hT : TalentiSharpSobolev4) :
    q.JointMeasurements φ W u d := by
  apply jointMeasurements_of_transport
  refine h.mono ?_
  rintro B ⟨s,m,mesh,align,ha,ht⟩
  exact ⟨s,m,mesh,align,ha.alarms hT,ht.resets.transport⟩

end Trajectory.Chart
end Critical
