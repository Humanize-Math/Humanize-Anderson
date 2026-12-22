import Critical.PathPackedWindow
import Critical.ContactArcExits

/-! One chart, a common mesh and the same physical masses for the
one-line continuation, the two-cutoff test and the short observation.
The exit argument chooses the first crossing of the actual zero mode. -/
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

def PackedWindows (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
    q.PackedTests φ W d B s m mesh align u

structure ArcEstimates (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ : ℝ) where
  d : LocalPlan (q.rate/2)
  power : 63 ≤ d.power
  speed : ρ ≤ q.rate
  contact : q.ArcExits φ W u
  paths : q.PackedWindows φ W u d

def ArcFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (h : q.ArcEstimates φ W u ρ), h.d.s.β = β

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}

theorem PackedWindows.windows (h : q.PackedWindows φ W u d) (hT : TalentiSharpSobolev4) :
    q.Windows φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,hw⟩,hb⟩
  exact ⟨s,m,mesh,align,hw.window hb hT⟩

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem ArcFamily.prefixes (h : ArcFamily φ W u) (hT : TalentiSharpSobolev4) :
    PrefixFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,a,rfl⟩
  have hwins := a.paths.windows hT
  obtain ⟨B,⟨s,m,mesh,align,hw⟩,hb,ht⟩ :=
    (hwins.and_eventually ((eventually_gt_atTop 0).and
      (Method.available W φ a.d q.hL a.power))).exists
  exact ⟨q,⟨a.d,a.power,a.speed,hw.continuation hb hT,a.contact.exits hT,
    hwins.measurements hT,hw.expansion hb hT (ht s m hw.basis)⟩,rfl⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_arcs (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ArcFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_prefixes (h.prefixes hT)

theorem critical_window_arcs (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ArcFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_arcs hT h).family

theorem theorem_1_1_from_arcs {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.ArcFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_arcs hT h).change_noise V

end Critical
