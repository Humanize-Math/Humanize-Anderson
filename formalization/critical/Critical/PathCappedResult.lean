import Critical.PathPrefixTravel
import Critical.PathRelativeResult

/-! Conditional theorem with prefix bounds on the physical supply,
including the terminal cutoff and the last dyadic return. -/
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
open FirstContact Shield

def CappedTests (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (t : Method.Survey W φ s m 2 B) (w : Method.Survey W φ s m q.L B) (C : ℝ) (r : Contact.Rates)
    (a z : Method.TailRange),
    0 < C ∧ d.s.β ≤ 10*s.δ ∧ m.ReadyBasis φ (2+1) B ∧
    q.OffTests φ W d B s m mesh align u ∧
    t.PrefixEstimates r a (Outer.threshold φ + 1) ∧
    w.PrefixEstimates r z (Outer.threshold φ + 1) ∧
    q.ReturnPaths φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

def CappedFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (d : LocalPlan (q.rate/2)), d.s.β = β ∧
      63 ≤ d.power ∧ ρ ≤ q.rate ∧ q.CappedTests φ W u d

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem CappedTests.relative (h : q.CappedTests φ W u d) :
    q.RelativeTests φ W u d := by
  refine h.mono ?_
  rintro B ⟨s,m,mesh,align,t,w,C,r,a,z,hC,hd,h₀,hw,ht,hz,ha⟩
  exact ⟨s,m,mesh,align,t,w,C,r,hC,hd,h₀,hw,ha.local_scans ht hz⟩

theorem CappedFamily.relative (h : CappedFamily φ W u) :
    RelativeFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,d,hβ,hp,hr,h⟩
  exact ⟨q,d,hβ,hp,hr,h.relative⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_capped (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.CappedFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_relative hT (h.relative)

theorem critical_window_capped (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.CappedFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_capped hT h).family

theorem theorem_1_1_from_capped {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.CappedFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_capped hT h).change_noise V

end Critical
