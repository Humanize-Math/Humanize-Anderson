import Critical.ContactSeedSurvey
import Critical.PathCappedResult

/-! The activation induction for the two contact scans is generated
from the physical prefixes, with a common bound on the marked constant mode. -/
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

def PeelTests (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (K C : ℝ) (r : Contact.Rates)
    (a z : Method.TailRange),
    1 ≤ K ∧ 8*(10*s.setup.δ)*K < 1/100 ∧ 0 < C ∧ d.s.β ≤ 10*s.δ ∧ m.ReadyBasis φ (2+1) B ∧
    q.OffTests φ W d B s m mesh align u ∧
    Method.PeelControl W φ s m 2 B (Outer.threshold φ + 1) r a ∧
    Method.PeelControl W φ s m q.L B (Outer.threshold φ + 1) r z ∧
    Method.PrefixMode W φ s m 2 B (Outer.threshold φ + 1) K r ∧
    Method.PrefixMode W φ s m q.L B (Outer.threshold φ + 1) K r ∧
    q.ReturnPaths φ W u s m (q.trackDirections φ W d B s m mesh align) B C r

def PeelFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (d : LocalPlan (q.rate/2)), d.s.β = β ∧
      63 ≤ d.power ∧ ρ ≤ q.rate ∧ q.PeelTests φ W u d

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}

theorem PeelTests.capped (h : q.PeelTests φ W u d) :
    q.CappedTests φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,K,C,r,a,z,hk,hk',hC,hd,h₀,hw,ht,hz,hm,hn,ha⟩,hb⟩
  obtain ⟨_,_,hp⟩ := hw.tests
  obtain ⟨_,_,_,_,_,hf,_,_⟩ := hp 1 zero_lt_one
  obtain ⟨f⟩ := hf.family
  obtain ⟨t,a',ht'⟩ := ht.survey (by norm_num) hb f hw.high hk hk' hm
  obtain ⟨w,z',hz'⟩ := hz.survey (by linarith only [hw.size]) hb f hw.high hk hk' hn
  exact ⟨s,m,mesh,align,t,w,C,r,a',z',hC,hd,h₀,hw,ht',hz',ha⟩

theorem PeelFamily.capped (h : PeelFamily φ W u) :
    CappedFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,d,hβ,hp,hr,h⟩
  exact ⟨q,d,hβ,hp,hr,h.capped⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_peel (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.PeelFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_capped hT (h.capped)

theorem critical_window_peel (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.PeelFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_peel hT h).family

theorem theorem_1_1_from_peel {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.PeelFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_peel hT h).change_noise V

end Critical
