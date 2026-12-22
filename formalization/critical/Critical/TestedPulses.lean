import Critical.OpenDirections
import Critical.TestedRuns
import Critical.TransitTestedPulse
import Critical.PulseRuns

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)



/-- The extra estimate on terminal directions is taken at the chosen
annulus. This makes no assertion about arbitrary vector fields. -/
def VisitSweeps (B γ κ : ℝ) : Prop :=
  ∀ᶠ V in atTop, ∀ᶠ J in atTop, ∀ C K₀ K₁ K₂,
    SweepTest (Batch.visitDirections W φ m B γ κ J V) W φ m B J V C K₀ K₁ K₂

variable {φ W d s m}
open Alarm.Selection

theorem TestedPulses.runs {hu : d.s.β ≤ 1/100000000} {H : ℝ}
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
    (hk : 0 < κ) (hκ : 8000000*(d.s.β/2) < 3*κ)
    (hvisit : VisitSweeps φ W d s m B γ κ) :
    TestedRuns φ W d s m (Batch.visitDirections W φ m B γ κ) B hu := by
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
  have he := Gauge.edge_ranges W φ m.half hB g.half h₁ hT hh
    (by change s.δ ≤ 4*(d.s.β/2); linarith only [hc.gap,s.beta]) (by linarith only [hu]) hg
  obtain ⟨C₀,hC₀⟩ := eventually_atTop.mp (Tangent.Origin.window φ)
  refine (h.and_eventually ((eventually_ge_atTop (1:ℝ)).and
    (ha.and (hs.and (ht.and (hf.and hvisit)))))).mono ?_
  rintro V ⟨⟨board,hV⟩,hv,hact,hcov,htrip,hfield,hsweep⟩
  have hsurvey := board.survey hu (he V)
  refine (hV.and_eventually ((eventually_gt_atTop (0:ℝ)).and
    (hact.and (hcov.and (htrip.and (hfield.and hsweep)))))).mono ?_
  rintro J ⟨hJ,hj,hact,hcov,htrip,hfield,hsweep⟩ b _ Kₓ δ₀ hδ
  obtain ⟨D,_,hD⟩ := Gauge.flight_rates W φ m g.profiles B J hu
  obtain ⟨C,K,δ,c,hk',hd,hc',hC,hK,h₄,hd',hd₀,hr,hr',⟨θ,hθ,hθ',M,hM,c₀,hc₀,F₀,hF₀,hb⟩,hsec⟩ :=
    hJ (max Kₓ (max (max (max C₀ 24) D) Tangent.Reading.charge)) δ₀ hδ
  obtain ⟨⟨⟨h₅,h₂₄⟩,hd₃⟩,hch⟩ :=
    show ((C₀ ≤ C ∧ 24 ≤ C) ∧ D ≤ C) ∧ Tangent.Reading.charge ≤ C by
      simpa only [max_le_iff] using ((le_max_right _ _).trans hC)
  refine ⟨C,K,δ,c,hk',hd,hc',(le_max_left _ _).trans hC,hK,(le_max_left _ _).trans h₄,
    hd',hd₀,hr,hr',⟨2,le_rfl,θ,hθ,by linarith only [hθ'],M,hM,?_⟩,
    κ,hk,hκ,Or.inr hsec,hsurvey⟩
  have hquiet := Batch.visit_quiet (γ:=γ) (κ:=κ) (J:=J) h₃ hg
    (zero_le_one.trans hv) (by linarith only [hu])
  have hslope := Gauge.slope_ready W φ m J hu h₂₄ (hC₀ C h₅ J) hfield g.profiles
  have htest := pulse_to_tested W φ m J V C (by linarith only [h₂₄]) hu hj hv
    hclip g.moving g.profiles hact htrip hc₀ hF₀ hh' hg (hsweep C K₀ K₁ K₂) 2 b
  filter_upwards [hb K₀ K₁ K₂,hfield,hD hd₃,hslope,hcov,hquiet,htest]
    with N hb' hf' hr' hs' hv' hq ht'
  exact ⟨hq,ht' hθ' hch hv' (hr' hf') hs' hb'⟩

end Critical.Trajectory.Chart
