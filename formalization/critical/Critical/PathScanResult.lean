import Critical.PathScanTravel
import Critical.JointBallWindow

/-! All tests use a single decision method, one pair of recorded
directions and a common clipping threshold at each chosen beta.
Initial and jump estimates for both exit tests are automatic. -/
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

def Scans (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ)
    (t : Method.Survey W φ s m 2 B) (w : Method.Survey W φ s m q.L B) (C K : ℝ),
    0 < C ∧ d.s.β ≤ 10*s.δ ∧ m.ReadyBasis φ (2+1) B ∧
    q.BallTests φ W d B s m mesh align u ∧
    q.ScansAt φ W u s m (q.trackDirections φ W d B s m mesh align) B C K t w

def ScanFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (d : LocalPlan (q.rate/2)), d.s.β = β ∧
      63 ≤ d.power ∧ ρ ≤ q.rate ∧ q.Scans φ W u d

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}

theorem Scans.exits (h : q.Scans φ W u d) (hT : TalentiSharpSobolev4) :
    q.ArcExits φ W u := by
  refine ⟨d.s.β,h.mono ?_⟩
  rintro B ⟨s,m,mesh,align,t,w,C,K,hC,hd,h₀,hw,ha⟩
  exact ⟨s,m,C,K,t,w,hC,hd,h₀,hw.basis,ha.leaves hT hC hw.rate hw.small hw.power⟩

theorem Scans.windows (h : q.Scans φ W u d) (hT : TalentiSharpSobolev4) :
    q.PackedWindows φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,_,_,_,_,_,_,_,hw,_⟩,hb⟩
  exact ⟨s,m,mesh,align,hw.packed hb hT⟩

theorem ScanFamily.arcs (h : ScanFamily φ W u) (hT : TalentiSharpSobolev4) :
    ArcFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,d,hβ,hp,hr,h⟩
  exact ⟨q,⟨d,hp,hr,h.exits hT,h.windows hT⟩,hβ⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_scans (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ScanFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_arcs hT (h.arcs hT)

theorem critical_window_scans (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ScanFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_scans hT h).family

theorem theorem_1_1_from_scans {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.ScanFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_scans hT h).change_noise V

end Critical
