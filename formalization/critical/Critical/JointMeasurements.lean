import Critical.JointDirections
import Critical.JointResult

/-! One family of measurements supplies both the comparison of two
cutoffs and the physical identification used by the mass observable. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Readout Shield
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

def JointMeasurements : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
    q.Alarms φ W u B s m ∧ q.JointPaths φ (Seed.copy W 0) u
      (q.physicalDirections φ W d B s m mesh align)

variable {q φ W u d}

theorem JointMeasurements.alarms (h : q.JointMeasurements φ W u d) :
    ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
      q.Alarms φ W u B s m ∧ q.ApproxIdentifies φ W u d B s m := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,ha,hp⟩,hB⟩
  exact ⟨s,m,ha,hp.approx hB⟩

theorem JointMeasurements.comparison (h : q.JointMeasurements φ W u d) :
    q.TwoPaths φ (Seed.copy W 0) u := by
  obtain ⟨B,s,m,mesh,align,_,hp⟩ := h.exists
  exact hp.twoPaths

open FirstContact

def JointMeasurements.observations {ρ : ℝ} (h : q.JointMeasurements φ W u d)
    (power : 63 ≤ d.power) (cont : q.Continuation φ (Seed.copy W 0) u)
    (contact : q.RawContacts φ (Seed.copy W 0) u
      (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ)) (Outer.threshold φ))
    (speed : ρ ≤ q.rate) (short : q.ExpansionTests φ (Seed.copy W 0) u) :
    q.ApproxObservations φ W u ρ where
  d := d
  power := power
  continuation := cont
  contact := contact
  speed := speed
  alarms := h.alarms
  comparison := h.comparison
  short := short

end Critical.Trajectory.Chart
