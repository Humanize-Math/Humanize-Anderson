import Critical.PathPeelResult
import Critical.MeanSetup

/-! Synchronise both first-contact estimates at a single second-order
allowance. No prescribed first-order bound is assumed here. -/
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

def EvolutionTests (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (u : ℝ) (d : LocalPlan (q.rate/2)) : Prop :=
  ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup)
    (mesh : q.RadialChoice d B s) (align : ℕ → Record.Box → Record.Box → ℝ),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ m.ReadyBasis φ (2+1) B ∧
    q.OffTests φ W d B s m mesh align u ∧
    ∃ᶠ l in atTop, Method.MeanPath.Scans W φ m 2 B (Outer.threshold φ + 1) (rateAt l) ∧
      Method.MeanPath.Scans W φ m q.L B (Outer.threshold φ + 1) (rateAt l) ∧ ∃ C : ℝ, 0 < C ∧
      q.ReturnPaths φ W u s m (q.trackDirections φ W d B s m mesh align) B C (rateAt l)

def EvolutionFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (d : LocalPlan (q.rate/2)), d.s.β = β ∧
      63 ≤ d.power ∧ ρ ≤ q.rate ∧ q.EvolutionTests φ W u d

variable {φ W u} {q : Chart} {d : LocalPlan (q.rate/2)}


theorem EvolutionTests.peel (h : q.EvolutionTests φ W u d) (hu : d.s.β ≤ 1/100000000) :
    q.PeelTests φ W u d := by
  refine (h.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro B ⟨⟨s,m,mesh,align,hd,hs,h₀,hw,ht⟩,hb⟩
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hh : s.setup.δ ≤ d.s.β := hs
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨_,_,hp⟩ := hw.tests
  obtain ⟨_,_,_,_,_,hf,_,_⟩ := hp 1 zero_lt_one
  obtain ⟨f⟩ := hf.family
  let J := Outer.threshold φ + 1
  obtain ⟨l,⟨ha,hz,C,hC,hr⟩,h₁,h₂⟩ := (ht.and_eventually
    ((scans W φ m 2 J f hb hm).and (scans W φ m q.L J f hb hm))).exists
  obtain ⟨a,ha,ha'⟩ := h₁ ha
  obtain ⟨z,hz,hz'⟩ := h₂ hz
  exact ⟨s,m,mesh,align,K,C,rateAt l,a,z,hK,hk',hC,hd,h₀,hw,ha,hz,ha',hz',hr⟩

theorem EvolutionFamily.peel (h : EvolutionFamily φ W u) :
    PeelFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨q,d,hβ,hp,hr,h⟩,hu⟩
  exact ⟨q,d,hβ,hp,hr,h.peel (hβ ▸ hu)⟩

end Trajectory.Chart

variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_evolution (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.EvolutionFamily φ W u) : Theorem11 φ W u :=
  theorem_1_1_peel hT h.peel

theorem critical_window_evolution (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.EvolutionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_evolution hT h).family

theorem theorem_1_1_from_evolution {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.EvolutionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_evolution hT h).change_noise V

end Critical
