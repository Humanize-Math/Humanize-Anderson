import Critical.ContactPhysical
import Critical.ContactRoute

/-! A common sharp Sobolev input at the two uses of activation.
The conditions involve physical moments and limits of local tests. -/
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

structure PhysicalEstimates (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ : ℝ) where
  d : LocalPlan (q.rate/2)
  power : 63 ≤ d.power
  speed : ρ ≤ q.rate
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.PhysicalExits φ W u
  paths : q.MeasuredPaths φ W u d
  short : q.ExpansionTests φ (Seed.copy W 0) u

def PhysicalFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (h : q.PhysicalEstimates φ W u ρ), h.d.s.β = β

variable {φ W u}

theorem PhysicalFamily.prefixes (h : PhysicalFamily φ W u) (hT : TalentiSharpSobolev4) :
    PrefixFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,a,rfl⟩
  exact ⟨q,⟨a.d,a.power,a.speed,a.continuation,a.contact.exits hT,
    a.paths.measurements hT,a.short⟩,rfl⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_physical_estimates (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.PhysicalFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_prefixes (h.prefixes hT)

theorem critical_window_physical_estimates (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.PhysicalFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_physical_estimates hT h).family

theorem theorem_1_1_from_physical_estimates {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.PhysicalFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_physical_estimates hT h).change_noise V

end Critical
