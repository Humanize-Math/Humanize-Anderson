import Critical.PathLocalTravel
import Critical.PathScanResult
import Critical.JointOffWindow

/-! The contact hypotheses are stated in terms of estimates at
one spatial origin. The two-path estimates use the same clipping
and decision method, with the off-ball input supplied by the
activation argument. -/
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

def RelativeTests (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (t : Method.Survey W φ s m 2 B) (w : Method.Survey W φ s m q.L B) (C : ℝ) (r : Contact.Rates),
    0 < C ∧ d.s.β ≤ 10*s.δ ∧ m.ReadyBasis φ (2+1) B ∧
    q.OffTests φ W d B s m mesh align u ∧
    q.LocalScansAt φ W u s m (q.trackDirections φ W d B s m mesh align) B C r t w

def RelativeFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (d : LocalPlan (q.rate/2)), d.s.β = β ∧
      63 ≤ d.power ∧ ρ ≤ q.rate ∧ q.RelativeTests φ W u d

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem RelativeTests.scans (h : q.RelativeTests φ W u d) (hT : TalentiSharpSobolev4) :
    q.Scans φ W u d := by
  refine h.mono ?_
  rintro B ⟨s,m,mesh,align,t,w,C,r,hC,hd,h₀,hw,ha⟩
  exact ⟨s,m,mesh,align,t,w,C,r.K,hC,hd,h₀,hw.ball hT,ha.scans⟩

theorem RelativeFamily.scans (h : RelativeFamily φ W u) (hT : TalentiSharpSobolev4) :
    ScanFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,d,hβ,hp,hr,h⟩
  exact ⟨q,d,hβ,hp,hr,h.scans hT⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_relative (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.RelativeFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_scans hT (h.scans hT)

theorem critical_window_relative (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.RelativeFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_relative hT h).family

theorem theorem_1_1_from_relative {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.RelativeFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_relative hT h).change_noise V

end Critical
