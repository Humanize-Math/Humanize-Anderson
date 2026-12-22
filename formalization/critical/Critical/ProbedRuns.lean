import Critical.TransitRuns
import Critical.OriginSampled
import Critical.ClockWickPaidTests
import Critical.TransitProbeTests

/-! The two mesh exponents are calibrated simultaneously. The same
sampling family covers the single-path and shifted-mass estimates. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


def ProbedRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop,
      ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∃ (a : Rules) (C : ℝ), K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.c ≤ d.s.β/60 ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, SampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        (∀ᶠ N in atTop, ChargedTests W φ m B J b.B N v r) ∧
        ∃ᶠ k in atTop, ∀ w : Batch W φ m B v k,
          let p := w.canonical
          let A := r.height φ d.s.β J
          p.Reached u J A f → (∀ v, p.Mounted v u J A f) →
          ∃ z : Batch.Transit, p.ProbeTests f A z r u J

variable {φ W u d s m} {r : Contact.Rates}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem ProbedRuns.transit {hu : d.s.β ≤ 1/100000000}
    (h : ProbedRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hpeel : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s m 2 B J r e)
    (hhalf : ∀ J : ℝ, ∃ e : Method.TailRange, Method.PeelControl W φ s.half m.half 2 B J r e)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hs' : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hd₀ : d.s.β ≤ 10*s.δ) (hd₁ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (hT : TalentiSharpSobolev4) (norms : Collar.normalized m)
    (hc' : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B)
    (screens : Alarm.Selection.Unbalanced.Screens W φ m 2 B (|m.badRate|+13))
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    TransitRuns φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hd₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  refine (h.and_eventually hv).mono ?_
  rintro R ⟨hR,hv⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at hv
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (hv.and
    ((eventually_ge_atTop (1:ℝ)).and ((eventually_gt_atTop
      (Method.Half.threshold φ 2 B ((3/2)*b.B)+1)).and
      (large_height φ r s.half.beta (2*b.B)))))).mono ?_
  rintro J ⟨hJ,hg,hj,hth,hA⟩ f hf K₀
  obtain ⟨e',he'⟩ := hhalf J
  have hp := Method.Half.range he' hs' hd₀ hA
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) r e' (|m.badRate|+12) :=
    ⟨hd₀,hs',hA,he',hp.bounds (by norm_num) hb g (by positivity) hc' hT hh hK hk' hm⟩
  obtain ⟨e,he⟩ := hpeel J
  obtain ⟨a,C,ha,hK,hk,hd,hr,⟨θ,ht,hθ,hb'⟩,hm,hw⟩ := hJ f hf (max K₀ (max 1 C₀))
  obtain ⟨ha',ha''⟩ := max_le_iff.mp ((le_max_right _ _).trans ha)
  let v := observe W φ m B J b.B a
  have hc : 0 ≤ C := zero_le_one.trans ha'
  refine ⟨a,C,ha',hK,(le_max_left _ _).trans hk,hd,hr,⟨θ,ht,hθ,?_⟩,
    ChargedTests.generator W φ m g hb he v (hg v) hm,hw.mono ?_⟩
  · filter_upwards [hb',h₀ C ha'' J,Gauge.base_window φ d.s.β J,
    Gauge.mode_window φ hc] with N hn hl hx hy
    exact (hn.expanded hl hx hy).measured hl
  intro k hk w p A hr hm
  obtain ⟨z,hz⟩ := hk w hr hm
  exact ⟨z,hz.transit hb hf hm hs data hj (by linarith only [hth]) norms screens⟩

end Critical.Trajectory.Chart
