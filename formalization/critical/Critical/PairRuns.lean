import Critical.UniformRuns
import Critical.TransitWideProof
import Critical.TransitPairGuide
import Critical.TangentWindTests
import Critical.ContinuedRuns
import Critical.TransitEndWindows
import Critical.PivotStill

/-! The selection step uses a single pivot, including its initial
conditions and its estimates for the final radius. -/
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


def PairSlopeRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
        let a := Gauge.wideInstrument W φ m B J b.B hk hd hc C α
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧ a.c ≤ δ₀ ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∀ᶠ N in atTop, SlopeSampledTests W φ m B J b.B N C θ a hu) ∧
        let v := observe W φ m B J b.B a
        Batch.StripTests W φ m B J b.B v

variable [StandardBorelSpace Ω] [Nonempty Ω]

def PairRuns (B : ℝ) (r : Contact.Rates) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∀ b : MassBox φ, b.clip = B → b.B = R → 1 ≤ b.M →
    (∀ i, b.time i = Seed.micro (2+1) B i) →
    ∃ᶠ J in atTop, ∀ f, MeasuredFamily W φ m u B J (r.height φ d.s.β J) b f →
      ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
        let a := Gauge.wideInstrument W φ m B J b.B hk hd hc C α
        K₀ ≤ C ∧
        184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/60 ∧ a.c ≤ δ₀ ∧
        (∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
          CubicFourierTests W φ m B J b.B N C θ M hu) ∧
        let v := observe W φ m B J b.B a
        Batch.StripTests W φ m B J b.B v


variable {φ W u d s m} {r : Contact.Rates}

theorem UniformRuns.pair
    {hu : d.s.β ≤ 1/100000000} (h : UniformRuns φ W d s m B hu) (u : ℝ) (r : Contact.Rates) :
    PairRuns φ W u d s m B r hu := by
  refine h.mono ?_
  intro R hR b _ hb _ _
  rw [← hb] at hR
  refine hR.mono ?_
  intro J hJ _ _ K₀ δ₀ hδ
  exact hJ K₀ δ₀ hδ

theorem PairRuns.slope {hu : d.s.β ≤ 1/100000000}
    (h : PairRuns φ W u d s m B r hu) (hb : 0 < B) (g : Alarm.Family m)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hclip' : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2))
    (hclip₂ : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half.half+2) (B/2))
    (hg₂ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m.half.half B N))
    (hcov₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m.half.half B J R N)
    (hgate₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m.half B J R N)
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m.half B N))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (hcov' : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m.half B J R N)
    (hgate : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    PairSlopeRuns φ W u d s m B r hu := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  refine (h.and_eventually (hcore.and (hfield.and (hcov.and (hcov'.and
    (hgate.and (hv.and (hcov₂.and hgate₂)))))))).mono ?_
  rintro R ⟨hR,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ b hb₁ hb₂ hb₃ hb₄
  rw [← hb₂] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  refine ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually (h₁.and (h₂.and (h₃.and (h₄.and
    (h₅.and (h₆.and (h₇.and (h₈.and (eventually_gt_atTop (0:ℝ))))))))))).mono ?_
  rintro J ⟨hJ,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,hj⟩ f hf K₀ δ₀ hδ
  obtain ⟨D,_,hD⟩ := StartTests.wide W φ m B J hu
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨θ,ht,hθ,M,hM,hb'⟩,hw⟩ :=
    hJ f hf (max K₀ (max (max C₀ 24) D)) δ₀ hδ
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hr,hr',⟨θ,ht,hθ,?_⟩,hw⟩
  let a := Gauge.wideInstrument W φ m B J b.B hk hd hc C α
  obtain ⟨⟨hC₀,h₂₄⟩,hd₃⟩ := show (C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C by
    simpa only [max_le_iff] using ((le_max_right _ _).trans hC)
  have hc' : c ≤ 1/100 := (show c ≤ d.s.β/60 from hr).trans (by linarith only [hu])
  have hs := wide_slope (θ:=θ) W φ m J b.B C α hb hu hclip hclip' hclip₂ h₄ h₇ hg₂ hα h₂₄ hg hj
    hk hd hc hK hc' (h₀ C hC₀ J) h₂ g.profiles
  filter_upwards [h₁,h₃,h₄,shared_sites h₅ hG (h₆ a),wide_sites h₅ h₈ hG (h₆ a),hs,hb',h₂,hD hd₃,
    WindTests.start W φ m B J hu (by linarith only [h₂₄] : 0 ≤ C),
    CumulantTests.annulus W φ m g.profiles B J hu (by linarith only [h₂₄] : 0 ≤ C),
    AnnulusTests.wind W φ m B ht hM]
    with N h₁ h₃ h₄ hy hh h hp hh' hi hf₀ han hwind
  exact h h₃ h₁ h₄ hy hh (hi hh' (hf₀ hh' (hwind (han hh' hp.cumulant))))

end Critical.Trajectory.Chart
