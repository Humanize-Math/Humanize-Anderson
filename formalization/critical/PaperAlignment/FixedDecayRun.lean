import PaperAlignment.FixedRuns
import PaperAlignment.DecayRun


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

variable {φ W d s m G} {r : Contact.Rates}

theorem ReferenceRuns.decays {hu : d.s.β ≤ 1/100000000}
    (h : ReferenceRuns φ W d s m G B hu) (hb : 0 < B) (g : Alarm.Family m)
    (hα : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2))
    (hread : Gauge.Readable W φ m B)
    (hread₁ : Gauge.Readable W φ m.half B)
    (hread₂ : Gauge.Readable W φ m.half.half B)
    (hcov₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m.half.half B J R N)
    (hgate₂ : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m.half B J R N)
    (hG : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hcore : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Core W φ m B J R N)
    (hfield : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.StrongSafe W φ m B J R N)
    (hcov : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m B J R N)
    (hcov' : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, Gauge.Covered W φ m.half B J R N)
    (hgate : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, GateWindow W φ m B J R N)
    (hv : ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ a : Rules, ∀ᶠ N in atTop,
      Gain W φ m B J R (r.height φ d.s.β J) N a) :
    DecayTested φ W d s m (fun J R => Gauge.guardReference W φ m B J R (G J R)) B := by
  obtain ⟨C₀,h₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  have hstub := Gauge.stub_controls W φ m hb hu hclip hcov' hcov₂ hread hread₁ hread₂
  refine (h.and_eventually (hcore.and (hfield.and (hcov.and
    (hstub.and (hgate.and (hv.and hgate₂))))))).mono ?_
  rintro R ⟨hR,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  refine (hR.and_eventually (h₁.and (h₂.and (h₃.and (h₄.and (h₅.and (h₆.and
    (h₇.and (eventually_gt_atTop (0:ℝ)))))))))).mono ?_
  rintro J ⟨hJ,h₁,h₂,h₃,⟨b,hb₀,hb₁⟩,h₅,h₆,h₇,hj⟩ K₀ δ₀ hδ
  obtain ⟨D,_,hD⟩ := Gauge.flight_rates W φ m g.profiles B J hu
  obtain ⟨C,K,δ,c,hk,hd,hc,hC,hK,hk',hd',hd₀,hr,hr',⟨f,hf,θ,ht,hθ,M,hM,hb'⟩⟩ :=
    hJ b hb₀ (max K₀ (max (max C₀ 24) D)) δ₀ hδ
  have hh : c ≤ d.s.β/60 := (show c ≤ d.s.β/240 from hr).trans (by linarith only [s.beta])
  refine ⟨C,K,δ,c,hk,hd,hc,(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans hk',
    hd',hd₀,hh,hr',θ,ht,hθ,M,hM,?_⟩
  let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
  obtain ⟨⟨hC₀,h₂₄⟩,hd₃⟩ := show (C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C by
    simpa only [max_le_iff] using ((le_max_right _ _).trans hC)
  have hs := local_speeds (Gauge.guardReference W φ m B J R (G J R)) (f:=f) (len:=b) (M:=M) W φ m J R C α g.profiles hu hclip hα
    h₂₄ hj ht hθ hM hk hd hc hK hd' hr (h₀ C hC₀ J) h₂ h₃
  have hdcy := local_decay (Gauge.guardReference W φ m B J R (G J R)) (f:=f) (len:=b) (M:=M) W φ m J R C α g.profiles hu hclip hα
    h₂₄ hj ht hθ hM hk hd hc hK hd' hr (h₀ C hC₀ J) h₂ h₃
  filter_upwards [h₁,h₂,h₃,hb₁ f hf,shared_sites h₅ hG (h₆ a),wide_sites h₅ h₇ hG (h₆ a),
    hs,hb',hD hd₃,hdcy] with N h₁ h₂ h₃ h₄ hy hw hs htest hrate hdcy
  exact ⟨hs (h₄ h₃ h₁) hy hw (hrate h₂) htest.1 htest.2,
    hdcy (h₄ h₃ h₁) (hrate h₂) htest.2⟩

end Critical.Trajectory.Chart
