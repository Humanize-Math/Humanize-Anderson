import PaperAlignment.VaryCrossTwinFlight
import Critical.TestedPulses

/-! The terminal comparison at equal coupling and matrix uses the
chosen live section. It is not a new test imposed on the slots. -/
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

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)

def TwinPulses (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  PulseRunsWith φ W d s m B κ hu
    (fun J V r => Batch.TwinSection W φ m B J V
      ((Batch.visitDirections W φ m B γ κ J V).limitRule r) κ)

variable {φ W d s m}
open Alarm.Selection

theorem OpenDirections.twin_sections {H : ℝ} (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4) (hβ : 2*d.s.β ≤ 1/100000000)
    (h : Alarm.OffBall.Clipping W φ H B) (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (h₂ : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (h₃ : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (h₄ : SeedRange φ (Seed.copy W 0) (2*d.s.β) 2 B)
    (hclip : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m.half+2) (B/2))
    (hp : Screens W φ m.half 2 B (Gauge.crudePrice m.half + 13))
    (hb : 40*d.s.β ≤ κ) (hk : 0 < κ) (hk' : 400000*κ ≤ γ) (hu : γ ≤ 1/1000)
    {ht : d.s.β ≤ 1/100000000} (hs : OpenDirections φ W d s m B κ ht)
    {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ' : ξ ≤ 1/100000)
    (ha : ∃ᶠ R in atTop, Batch.AdaptiveWindows W φ m.half B R ξ) :
    TwinPulses φ W d s m B γ κ ht := by
  obtain ⟨g⟩ := hc.family
  have hh : 103 < m.H := by rw [hc.score]; norm_num
  have hg := gate_gauges m hc.step h₂
  have hg' := gate_gauges m.half (show d.s.β/2 ≤ 10*s.half.δ by
    exact (half_le_self s.beta.le).trans hc.step) h₃
  have hcores := Gauge.half_cores g hh hB hc.gap.le ht hT hp
  have hrare : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := h
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hc.price,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hw := Gauge.full_windows W φ m g hc.basis.normalized hh hB hc.gap.le ht hT h₁ hrare
  obtain ⟨R,hR,hr,hposR⟩ := (ha.and_eventually (hw.and (eventually_gt_atTop (0:ℝ)))).exists
  obtain ⟨T,hw',hposT⟩ := (hr.and (eventually_gt_atTop (0:ℝ))).exists
  have hw₀ := Batch.section_windows hg' hw'
  have hdir := DirectionRunsWith.pulse hs hc hB hT hg
  refine (hdir.and_eventually (hcores.and ((eventually_ge_atTop (0:ℝ)).and
    (eventually_ge_atTop (2*R))))).mono ?_
  rintro V ⟨⟨hV,hJ⟩,hv,hpos,hVR⟩
  have hEdge := Gauge.edge_ranges W φ m.half hB g.half h₁ hT hh
    (by change s.δ ≤ 4*(d.s.β/2); linarith only [hc.gap,s.beta]) (by linarith only [ht]) hg' V
  have hmass := hV.mass_windows ht hclip hcores hEdge hposR hVR hposT
  obtain ⟨U,hm⟩ := (hc.mass_comparisons hB hT hβ h h₁ h₂ h₃ h₄
    hclip hp hb hk hk' hu V).exists
  refine ⟨hV,(hJ.and_eventually (hm.and (hv.and (hw₀.and (hw'.and (eventually_gt_atTop T)))))).mono ?_⟩
  rintro J ⟨hJ,hf,hcore,hwin,⟨_,A,_,_,ha⟩,hj'⟩ K₀ δ₀ hδ
  have hj := hposT.trans hj'
  obtain ⟨C,K,δ,c,hK,hd,hc',hC,hC',hK',hd',hd₀,hr,hr',hm',_⟩ := hJ K₀ δ₀ hδ
  have hterm := hV.terminal_windows ht hclip hcores hEdge hposR hVR hposT
  let δ₁ := (1:ℝ)/400
  have hδ₁ : 0 < δ₁ := by norm_num [δ₁]
  have hδ₂ : δ₁ < 1/200 := by norm_num [δ₁]
  have hξ : 2*ξ+δ₁ < 1/2 := by linarith only [hδ₂,hξ']
  have hγ : 2*d.s.β ≤ γ := by linarith only [hb,hk,hk']
  have hrot := Batch.AdaptiveWindows.rotating (m:=m) (s:=s) hR hγ hu hposT hterm hclip hcores hmass
  obtain ⟨D,K₁,hD,hK₁,hsides⟩ := hrot.points g.half ht hγ
    hu hposT hδ₂ hδ₁.le hterm hB hT hposR.le hclip hcores hmass hδ₁ hξ₀
    (by linarith only [hδ₁,hξ])
  have hbounds := hsides.sides hposT hj' (by linarith only [hu] : γ ≤ 1/4)
    hK₁ hD hξ (A:=A) (fun d => (ha d).mono fun _ hz => hz.2) hf
  obtain ⟨clock₀,hside⟩ := hbounds
  have hstrip := Batch.strip_ranges m hg' hj
    (show 2*d.s.β ≤ γ by linarith only [hb,hk,hk']) (by linarith only [hu] : γ ≤ 1/4)
  refine ⟨C,K,δ,c,hK,hd,hc',hC,hC',hK',hd',hd₀,hr,hr',hm',
    K₁,δ₁,hK₁,hδ₁,?_⟩
  have hv : 5*R ≤ 9/2*V := by linarith only [hVR,hpos]
  let a := observe W φ m B J V (Gauge.wideInstrument W φ m B J V hK hd hc' C α)
  have htest := Batch.visit_rates_of_limit m hg' hcore hclip hpos
    (by linarith only [hb,hk,hk']) hu hk hk' a (fun _ _ => Set.Subset.rfl)
  exact (hside.sides hwin hv hK₁ hk hf).twin_intervals hstrip hk hf htest

theorem TwinPulses.runs {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : TwinPulses φ W d s m B γ κ hu) (hc : Calibrated φ W d s m B H)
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
    TwinRuns φ W d s m (Batch.visitDirections W φ m B γ κ) B hu := by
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
    κ,hk,hκ,hsec,hsurvey⟩
  have hquiet := Batch.visit_quiet (γ:=γ) (κ:=κ) (J:=J) h₃ hg
    (zero_le_one.trans hv) (by linarith only [hu])
  have hslope := Gauge.slope_ready W φ m J hu h₂₄ (hC₀ C h₅ J) hfield g.profiles
  have htest := pulse_to_tested W φ m J V C (by linarith only [h₂₄]) hu hj hv
    hclip g.moving g.profiles hact htrip hc₀ hF₀ hh' hg (hsweep C K₀ K₁ K₂) 2 b
  filter_upwards [hb K₀ K₁ K₂,hfield,hD hd₃,hslope,hcov,hquiet,htest]
    with N hb' hf' hr' hs' hv' hq ht'
  exact ⟨hq,ht' hθ' hch hv' (hr' hf') hs' hb'⟩

end Critical.Trajectory.Chart
