import Critical.TestedRuns
import PaperAlignment.AmplitudeLocal

/-! No change of probing family or coefficients with the scalar test.
The test norm bound only affects the lower threshold on N. -/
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



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable (G : ℝ → ℝ → DirectionTest)

def ScalarStrips {β : ℝ} {q : Seed.Plan β} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ C ≥ (24:ℝ), ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0,
    ∀ E : ℝ, ∀ᶠ N in atTop, AmplitudeStrip W φ m B J R N C θ M E

variable {φ W d s m G}

theorem TestedRuns.scalar_strips {hu : d.s.β ≤ 1/100000000}
    (h : TestedRuns φ W d s m G B hu) (g : Alarm.Family m)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    : ScalarStrips φ W m B := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  refine (h.and_eventually (hfield.and hcov)).mono ?_
  rintro R ⟨hR,hr,hc⟩
  refine (hR.and_eventually (hr.and (hc.and (eventually_gt_atTop (0:ℝ))))).mono ?_
  rintro J ⟨hJ,h₂,h₃,hj⟩
  obtain ⟨D,_,hD⟩ := Gauge.flight_rates W φ m g.profiles B J hu
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,_,_,_,_,_,_,⟨f,_,θ,ht,hθ,M,hM,hb'⟩,_⟩ :=
    hJ (fun _ => 1) (fun _ => Nat.zero_lt_one) (max (max C₀ 24) D) 1 zero_lt_one
  obtain ⟨⟨hC₀,h₂₄⟩,hd₃⟩ := show (C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C by
    simpa only [max_le_iff] using hC
  refine ⟨C,h₂₄,θ,ht,hθ,M,hM,?_⟩
  intro E
  have ha := amplitude_local (G J R) (f:=f) (len:=fun _ => 1) (M:=M) W φ m J R C E
    g.profiles hu hclip h₂₄ hj ht hθ hM (h₀ C hC₀ J) h₂ h₃
  filter_upwards [h₂,hD hd₃,hb',ha] with N hf hr htest hq
  exact hq (hr hf) htest.2

end Critical.Trajectory.Chart
