import Critical.MaskPrefix
import Critical.ChartResult

/-! The two local probability estimates on the actual recursively
defined masks suffice in the physical-record version of Theorem 1.1. -/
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

structure Shielded (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ β : ℝ) where
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.RawContacts φ (Seed.copy W 0) u
    (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  trials : ∃ᶠ B in atTop, ∃ s : Seed.Plan β, ∃ m : Shield.Method s.setup,
    q.TrialTests φ W u B s m
  comparison : q.TwoPaths φ (Seed.copy W 0) u
  short : q.ExpansionTests φ (Seed.copy W 0) u
  readout : q.LocalMeasurements φ (Seed.copy W 0) u

def Tests : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ p : Chart, Nonempty (p.Shielded φ W u ρ β)

variable {φ W u}

theorem Tests.family (h : Tests φ W u) : Family φ (Seed.copy W 0) u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,⟨hs⟩⟩
  refine ⟨p,⟨⟨⟨hs.continuation,hs.contact,hs.speed,hs.trials.mono ?_⟩,
    hs.comparison,hs.short,hs.readout⟩⟩⟩
  rintro B ⟨s,m,t⟩
  exact ⟨s,t.cells⟩

end Trajectory.Chart
variable {φ W u}

theorem theorem_1_1_masks (h : Trajectory.Chart.Tests φ W u) : Theorem11 φ W u :=
  theorem_1_1_product h.family

theorem critical_window_masks (h : Trajectory.Chart.Tests φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν :=
  (theorem_1_1_masks h).family

end Critical
