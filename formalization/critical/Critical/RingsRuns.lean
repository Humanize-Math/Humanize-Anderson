import Critical.RingsJoin
import Critical.WardRuns

/-! Only the estimates on the actual fast coordinates and the
vertical interpolations are required for the two-path comparison.
The terminal mass response and the alignment come from the physical
profile on the given mesh. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance ringsPathInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure FacetPathTests (B J : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
    (align : ℕ → Record.Box → Record.Box → ℝ)
    (r : Contact.Rates) (b : MassBox φ) : Prop where
  massRate : 0 < q.massRate
  power : 0 < q.η
  upper : q.η < 1
  last : q.LastRecord d u
  single : q.SinglePath u
  short : q.CubicSpatial φ W u d B s m (q.radialChoice d B s)
  tests : ∃ σ : ℝ, 0 < σ ∧ ∀ R : ℝ, 0 < R →
      let scope := Method.Half.Domain W φ m q.L B J (4*(2*b.B))
      q.OffSteps φ W d B s m (q.radialChoice d B s) align u scope R ∧
      q.OffFacets φ W d B s m (q.radialChoice d B s) scope align u R σ
  backward : ∃ C : ℝ, 0 < C ∧
    q.Backward φ W u s m (q.trackDirections φ W d B s m (q.radialChoice d B s) align) B C r

variable {φ W u q d s m align} {k : ℕ} {b : MassBox φ}
  {J : ℝ} {e : Method.TailRange}

theorem FacetPathTests.cubic (h : q.FacetPathTests φ W u d B J s m align r b)
    (g : Alarm.Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : s.δ ≤ d.s.β)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (norms : Collar.normalized m) (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B) :
    q.CubicPathTests φ W u d B J s m align r b := by
  obtain ⟨σ,hσ,hp⟩ := h.tests
  refine ⟨h.massRate,h.power,h.upper,h.last,h.single,h.short,⟨σ,hσ,?_⟩,h.backward⟩
  intro R hR
  exact ⟨(hp R hR).1,(hp R hR).2.lifts hR h.single g hh hb hδ hu hT norms hc hc'⟩

end Critical.Trajectory.Chart

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance ringsRunsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def FacetRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ a : Rules, K₀ ≤ a.K ∧ a.δ ≤ 1/100 ∧ a.c ≤ d.s.β/60 ∧
        (∀ᶠ N in atTop, HasBalances W φ m B J b.B N a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, OperatorTests W φ m B J b.B N v) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.FacetPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}

theorem FacetRuns.operator (h : FacetRuns φ W u d s m B r)
    (g : Alarm.Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : s.δ ≤ d.s.β)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (norms : Collar.normalized m) (hc : Alarm.OffBall.Clipping W φ 64 B)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B) :
    OperatorRuns φ W u d s m B r := by
  refine h.mono ?_
  intro R hR b hB hR' hM ht
  refine (hR b hB hR' hM ht).mono ?_
  intro J hJ f hf K₀
  obtain ⟨a,ha,hd,hc₀,he,hv,hk⟩ := hJ f hf K₀
  refine ⟨a,ha,hd,hc₀,he,hv,hk.mono ?_⟩
  intro k hk w p A hr hm
  obtain ⟨q,align,hs⟩ := hk w hr hm
  exact ⟨q,align,hs.cubic g hh hb hδ hu hT norms hc hc'⟩

end Critical.Trajectory.Chart

