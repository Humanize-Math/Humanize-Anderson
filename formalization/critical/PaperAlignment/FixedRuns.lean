import Critical.TestedPulses
import PaperAlignment.FixedSweep

/-! Require the extra estimates during selection, before smoothing. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable (G : ℝ → ℝ → DirectionTest)

def ReferenceRuns (B : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∀ b : ℕ → ℕ, (∀ i, 0 < b i) →
    ∀ K₀ : ℝ, ∀ δ₀ > (0:ℝ), ∃ (C K δ c : ℝ) (hk : 1280 ≤ K) (hd : 0 < δ) (hc : 0 < c),
      let a := Gauge.wideInstrument W φ m B J R hk hd hc C α
      K₀ ≤ C ∧
      184*(1+C)*64 ≤ a.K ∧ K₀ ≤ a.K ∧ a.δ ≤ 1/400 ∧ a.δ ≤ δ₀ ∧ a.c ≤ d.s.β/240 ∧ a.c ≤ δ₀ ∧
      ∃ f : ℕ, 2 ≤ f ∧ ∃ θ > 0, θ ≤ 1/5000 ∧ ∃ M > 0, ∀ᶠ N in atTop,
        QuietAt (Gauge.guardReference W φ m B J R (G J R)) W φ m B J R N ∧ TestedFlight (Gauge.guardReference W φ m B J R (G J R)) W φ m B J R N C θ M hu f b
variable {γ κ : ℝ} {G}
variable {φ W d s m}
open Alarm.Selection

theorem TestedPulses.reference_runs {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : TestedPulses φ W d s m B γ κ hu) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H)
    (h₁' : Gauge.HeatSource W φ m.half B H)
    (h₂' : Gauge.HeatSource W φ m.half.half B H)
    (hread : Gauge.Readable W φ m B)
    (hvisit : VisitSweeps φ W d s m B γ κ) :
    ReferenceRuns φ W d s m (Batch.visitDirections W φ m B γ κ) B hu := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hs := Gauge.covered g hh hB h₁ hc.gap.le hu hT h₃ hc.screens
  have hg := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    change d.s.β/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed
  have hg₂ := gate_gauges m.half.half (show d.s.β/2/2 ≤ 10*s.half.half.δ by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [hc.step,s.beta]) hseed₂
  obtain ⟨K₀,hK₀⟩ := Gauge.Slice.warm_stages h₀ g
  obtain ⟨K₁,hK₁⟩ := Gauge.Slice.warm_stages h₁' g.half
  obtain ⟨K₂,hK₂⟩ := Gauge.Slice.warm_stages h₂' g.half.half
  have hh' : ∀ c, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A,
      Gauge.Board.SweepStages s K₀ K₁ K₂ c := by
    intro c
    filter_upwards [hK₀ c,hK₁ c,hK₂ c] with A h₀ h₁ h₂ s
    exact ⟨h₀ s,h₁,h₂⟩
  have hclip := h₀.clipping hhalf
  have ha := Gauge.Board.pulse_activity W φ m hB g hT hh hc.gap.le hu h₃
  have ht := Gauge.padded_triple W φ m hB g h₁ hT hh hc.gap.le hu h₃ hg hg₂
  have hf := Gauge.strong_safe g hh hB hclip hc.gap.le hu hT h₃ hc.screens
  obtain ⟨C₀,hC₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  refine (h.and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (ha.and (hs.and (ht.and (hf.and (hvisit.and hread))))))).mono ?_
  rintro V ⟨⟨_,hV⟩,hv,hact,hcov,htrip,hfield,hsweep,hpre⟩
  refine (hV.and_eventually ((eventually_gt_atTop (0:ℝ)).and
    (hact.and (hcov.and (htrip.and (hfield.and (hsweep.and hpre))))))).mono ?_
  rintro J ⟨hJ,hj,hact,hcov,htrip,hfield,hsweep,_,_,hpre⟩ b _ Kₓ δ₀ hδ
  obtain ⟨D,_,hD⟩ := Gauge.flight_rates W φ m g.profiles B J hu
  obtain ⟨C,K,δ,c,hk',hd,hc',hC,hK,h₄,hd',hd₀,hr,hr',⟨θ,hθ,hθ',M,hM,c₀,hc₀,F₀,hF₀,hb⟩,_⟩ :=
    hJ (max Kₓ (max (max (max C₀ 24) D) Tangent.Reading.charge)) δ₀ hδ
  obtain ⟨⟨⟨h₅,h₂₄⟩,hd₃⟩,hch⟩ :=
    show ((C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C) ∧ Tangent.Reading.charge ≤ C by
      simpa only [max_le_iff] using ((le_max_right _ _).trans hC)
  refine ⟨C,K,δ,c,hk',hd,hc',(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans h₄,
    hd',hd₀,hr,hr',2,le_rfl,θ,hθ,by linarith only [hθ'],M,hM,?_⟩
  have hquiet := Batch.visit_quiet (γ:=γ) (κ:=κ) (J:=J) h₃ hg
    (zero_le_one.trans hv) (by linarith only [hu])
  have hslope := Gauge.slope_ready W φ m J hu h₂₄ (hC₀ C h₅ J) hfield g.profiles
  have hguard := (hsweep C K₀ K₁ K₂).reference hB hj (zero_lt_one.trans_le hv) hu hclip
    htrip hg ((hpre 2 le_rfl).mono fun _ ht => ht.site)
  have htest := pulse_to_tested W φ m J V C (by linarith only [h₂₄]) hu hj hv
    hclip g.moving g.profiles hact htrip hc₀ hF₀ hh' hg hguard 2 b
  filter_upwards [hb K₀ K₁ K₂,hfield,hD hd₃,hslope,hcov,hquiet,htest]
    with N hb' hf' hr' hs' hv' hq ht'
  exact ⟨fun n hn w hw ha v => Gauge.ref_off ha (hq n hn w hw ha v),ht' hθ' hch hv' (hr' hf') hs' hb'⟩

end Critical.Trajectory.Chart
