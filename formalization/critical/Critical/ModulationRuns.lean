import Critical.ModulationStrip
import Critical.MeterChoice
import Critical.BornRuns

/-! The two clocks are built from the same physical projections.
A signed local boundary system supplies each velocity. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance projectedRunsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def ProjectedRuns (B : ℝ) (r : Contact.Rates) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), 0 ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∀ᶠ N in atTop, BlockTests W φ m B J b.B N C a) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, ProjectedTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ (q : Chart) (align : ℕ → Record.Box → Record.Box → ℝ),
            let v := p.mount f A (p.laid (q.dimensions α (by norm_num : (0:ℝ) < 2)))
            v.PhysicalPathTests φ W u d B J s m align r b

variable {φ W u d s m} {r : Contact.Rates}


theorem ProjectedRuns.frozen (h : ProjectedRuns φ W u d s m B r)
    (hu : d.s.β ≤ 1/100000000) (hb : 0 < B) (g : Alarm.Family m)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    FrozenRuns φ W u d s m B r := by
  refine (h.and_eventually hv).mono ?_
  rintro R ⟨hR,hv⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and (eventually_ge_atTop (0:ℝ)))).mono ?_
  rintro J ⟨hJ,hg,hj⟩ f hf K₀
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨a,C,hC,hK,hk,hd,hc,ha,ht,hw⟩ := hJ f hf K₀
  let v := observe W φ m B J b.B a
  have hd' : a.δ ≤ 1/100 := by linarith only [hd]
  have hk' : 1 ≤ a.K := by linarith only [a.size]
  refine ⟨a,hk,hd',hc,?_,projected_tests W φ m g hb hj he v hk' hd' (hg v) ht,hw⟩
  filter_upwards [block_measures W φ m J b.B hu hclip hC,ha] with N hn hn'
  exact hn a hd hK (by linarith only [hc,hu]) hn'

end Critical.Trajectory.Chart
