import Critical.SamplingAverages
import Critical.SamplingEndpoints
import Critical.MaskResult

/-! No single-site comparison or averaging hypothesis remains in
this version of the critical-window implication. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

namespace Trajectory.Chart
open FirstContact

structure Activated (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ β : ℝ) where
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.RawContacts φ (Seed.copy W 0) u
    (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  alarms : ∃ᶠ B in atTop, ∃ s : Seed.Plan β, ∃ m : Shield.Method s.setup,
    q.Alarms φ W u B s m
  comparison : q.TwoPaths φ (Seed.copy W 0) u
  short : q.ExpansionTests φ (Seed.copy W 0) u
  readout : q.LocalMeasurements φ (Seed.copy W 0) u

def AlarmFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ p : Chart, Nonempty (p.Activated φ W u ρ β)

variable {φ W u}


theorem AlarmFamily.tests (h : AlarmFamily φ W u) : Tests φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,⟨hs⟩⟩
  refine ⟨p,⟨⟨hs.continuation,hs.contact,hs.speed,?_,hs.comparison,hs.short,hs.readout⟩⟩⟩
  refine (hs.alarms.and_eventually (Shield.Method.averages W φ)).mono ?_
  rintro B ⟨⟨s,m,t⟩,hb⟩
  exact ⟨s,m,t.trials hs.comparison.single hs.continuation
    (hb m (add_nonneg p.hL zero_le_one) t.basis)⟩

end Trajectory.Chart
variable {φ W u}

theorem theorem_1_1_alarms (h : Trajectory.Chart.AlarmFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_masks h.tests

theorem critical_window_alarms (h : Trajectory.Chart.AlarmFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_alarms h).family

end Critical
