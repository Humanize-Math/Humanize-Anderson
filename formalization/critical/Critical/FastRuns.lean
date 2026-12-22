import Critical.MeterRuns
import Critical.FastCosts

/-! The physical comparison uses the actual terminal readout, its
projected cumulants and the explicit anchor derivative. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance costPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {B K C ρ : ℝ}
  (d : LocalPlan (q.rate/2)) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (align : ℕ → Record.Box → Record.Box → ℝ)
  {r : Contact.Rates} {a z : Method.TailRange}



open Method.Vary Method.MeanPath

structure CostPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (b : MassBox φ) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  last : q.LastRecord d u
  single : q.SinglePath u
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*(2*b.B))
      q.OffSteps φ W d B s m (q.radialChoice d B s) align u scope R ∧
      q.OffCosts φ W d B s m (q.radialChoice d B s) scope align u R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m (q.radialChoice d B s) align) B C r

variable {φ W u q d s m align} {k : ℕ} {b : MassBox φ}
  {J : ℝ} {e : Method.TailRange}

theorem CostPathTests.physical (h : q.CostPathTests φ W u d B J s m align r b) :
    q.PhysicalPathTests φ W u d B J s m align r b := by
  obtain ⟨σ,hσ,hc⟩ := h.tests
  refine ⟨h.massRate,h.power,h.upper,h.last,h.single,⟨σ,hσ,?_⟩,h.backward⟩
  intro R hR
  exact ⟨(hc R hR).1,(hc R hR).2.facets hR h.single⟩

end Critical.Trajectory.Chart

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def CostRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), 0 ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∀ᶠ N in atTop, Focused W φ m B J b.B N C a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, ProjectedTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.CostPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}


theorem CostRuns.focused (h : CostRuns φ W u d s m B r) : FocusedRuns φ W u d s m B r := by
  refine h.mono (fun R hR b h₁ h₂ h₃ h₄ => (hR b h₁ h₂ h₃ h₄).mono ?_)
  intro J hJ f hf K₀
  obtain ⟨a,C,hC,hK,hk,hd,hc,ha,ht,hr⟩ := hJ f hf K₀
  refine ⟨a,C,hC,hK,hk,hd,hc,ha,ht,hr.mono ?_⟩
  intro k hk w p A hp hm
  obtain ⟨q,align,h⟩ := hk w hp hm
  exact ⟨q,align,h.physical⟩

end Critical.Trajectory.Chart

