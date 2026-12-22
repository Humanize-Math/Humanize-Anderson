import Critical.ContactExits
import Critical.JointMeasurements

/-! First contact, near-critical paths and the short-scale test.
The prefix and path estimates may all be proved on a standard Borel
realization. The resulting kernel family works on every noise space. -/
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

structure PrefixEstimates (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ : ℝ) where
  d : LocalPlan (q.rate/2)
  power : 63 ≤ d.power
  speed : ρ ≤ q.rate
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.FirstExits φ W u
  paths : q.JointMeasurements φ W u d
  short : q.ExpansionTests φ (Seed.copy W 0) u

def PrefixFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (h : q.PrefixEstimates φ W u ρ), h.d.s.β = β

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem PrefixFamily.observations (h : PrefixFamily φ W u) :
    ApproxObservationFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,a,rfl⟩
  exact ⟨q,a.paths.observations a.power a.continuation a.contact.contacts a.speed a.short,rfl⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_prefixes (h : Trajectory.Chart.PrefixFamily φ W u) :
    Theorem11 φ W u := h.observations.result

theorem critical_window_prefixes (h : Trajectory.Chart.PrefixFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_prefixes h).family

theorem theorem_1_1_from_prefixes {Y : Type*} [MeasurableSpace Y] {Q : ProbabilityMeasure Y}
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (h : Trajectory.Chart.PrefixFamily φ W u) : Theorem11 φ V u :=
  (theorem_1_1_prefixes h).change_noise V

end Critical
