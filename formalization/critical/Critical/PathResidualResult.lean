import Critical.PathEvolutionResult
import Critical.MeanResidual
import Critical.PathGuardReturn

/-! The two low orders and both record tolerances are derived. The
remaining tests concern the physical response and the residuals. -/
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


open Method.MeanPath

def ResidualTests (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ m.ReadyBasis φ (2+1) B ∧
    q.OffTests φ W d B s m mesh align u ∧
    ∃ᶠ l in atTop, Method.MeanPath.Residual W φ m 2 B (Outer.threshold φ + 1) (rateAt l) ∧
      Method.MeanPath.Residual W φ m q.L B (Outer.threshold φ + 1) (rateAt l) ∧ ∃ C : ℝ, 0 < C ∧
      q.Backward φ W u s m (q.trackDirections φ W d B s m mesh align) B C (rateAt l)

def ResidualFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (d : LocalPlan (q.rate/2)), d.s.β = β ∧
      63 ≤ d.power ∧ ρ ≤ q.rate ∧ q.ResidualTests φ W u d

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}



theorem ResidualTests.evolution (h : q.ResidualTests φ W u d) (hT : TalentiSharpSobolev4) :
    q.guarded.EvolutionTests φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,hd,hs,h₀,hw,ht⟩,hb⟩
  obtain ⟨_,_,hp⟩ := hw.tests
  obtain ⟨_,_,_,_,_,hf,_,_⟩ := hp 1 zero_lt_one
  obtain ⟨f⟩ := hf.family
  let J := Outer.threshold φ + 1
  refine ⟨s,m,mesh,align,hd,hs,h₀,hw.guarded,?_⟩
  refine (ht.and_eventually ((residual_scans W φ m 2 J f hb hT).and
    (residual_scans W φ m q.L J f hb hT))).mono ?_
  rintro l ⟨⟨ha,hz,C,hC,hr⟩,h₁,h₂⟩
  exact ⟨h₁ ha,h₂ hz,C,hC,hr.returns⟩

theorem ResidualFamily.evolution (h : ResidualFamily φ W u) (hT : TalentiSharpSobolev4) :
    EvolutionFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨q,d,hβ,hp,hr,h⟩
  exact ⟨q.guarded,d,hβ,hp,hr,h.evolution hT⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_residual (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ResidualFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_evolution hT (h.evolution hT)

theorem critical_window_residual (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ResidualFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_residual hT h).family

theorem theorem_1_1_from_residual {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.ResidualFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_residual hT h).change_noise V

end Critical
