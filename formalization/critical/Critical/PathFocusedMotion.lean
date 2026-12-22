import Critical.MeterRuns

/-! Physical motion from pointwise tests in one reference grid per
strip. The derivative estimate is only needed at each chosen center. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance focusChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

def FocusedMotionInputs : Prop :=
  ∃ H ≥ 0, ∃ᶠ B in atTop, ∃ (s : Seed.Plan d.s.β) (m : Method s.setup),
    d.s.β ≤ 10*s.δ ∧ s.δ ≤ d.s.β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
    m.ReadyBasis φ (2+1) B ∧ Gauge.crudePrice m + 2 ≤ H ∧
    ∃ᶠ l in atTop, FocusedRuns φ W u d s m B (rateAt l)

def FocusedMotionFamily : Prop :=
  ∃ ρ > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (α : ℝ) (d : LocalPlan (α/2)),
      d.s.β = β ∧ 63 ≤ d.power ∧ ρ ≤ α ∧ 20*α ≤ 1 ∧ FocusedMotionInputs φ W u d

variable {φ W u d} [StandardBorelSpace Ω] [Nonempty Ω]

theorem FocusedMotionInputs.observations (h : FocusedMotionInputs φ W u d)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ α)
    (hr : 0 < ρ) (hs' : 20*α ≤ 1) (hu : d.s.β ≤ 1/100000000) :
    ∃ (q : Chart) (p : q.FixedObservations φ W u ρ), p.d.s.β = d.s.β := by
  have hL : (0:ℝ) < 2 := by norm_num
  obtain ⟨H,hH,h⟩ := h
  have hc' : ∀ᶠ B in atTop, Alarm.OffBall.Clipping W φ H (B/2) :=
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually
      (Alarm.OffBall.clipping W φ hH)
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hclip₆₄,hB,hseed,⟨hc,hc₂⟩,hv,hg⟩ := (h.and_eventually
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and ((fixed_range φ W d hL.le hp).and
      ((seed_range (β := d.s.β/2) φ (Seed.copy W 0) hL.le).and
        (((Alarm.OffBall.clipping W φ hH).and hc').and ((calibrate_closed W φ u hu hT).and
          (Gauge.exists_large (β := d.s.β) W φ))))))).exists
  have hb := hB.positive
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hruns,hscarce,h₁,hhalf,h₃,hgain⟩ := (ht.and_eventually
    ((Spatial.all_scarce W φ m 2 (by norm_num) g hh hb hclip₆₄ hδ hu hT).and
      ((uniform_closed W φ m 2 (by norm_num) g hb hT).and
      ((uniform_closed W φ m.half 2 (by norm_num) g.half hb hT).and
        ((hv s m hd hδ g hh).and (gains W φ m g hh hb hδ hu hT)))))).exists
  have hfull := h₁
  obtain ⟨a,hta,hm₁⟩ := h₁ (Outer.threshold φ + 1)
  have hc'' : Alarm.OffBall.Clipping W φ (Gauge.crudePrice m+2) (B/2) := by
    obtain ⟨T,hT'⟩ := hc₂
    exact ⟨T,fun i hi hs => (hT' i hi hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip]) i.length_pos.le))⟩
  have hl := hruns.generated hu hb g hc'' (fun J => by
    obtain ⟨e,he,_⟩ := hfull J
    exact ⟨e,he⟩) (hg s m hd) hscarce hgain
  obtain ⟨R,hR,⟨b,hb₁,hb₂,hb₃,hb₄,hJ⟩,hgain,hready⟩ := (hl.and_eventually
    (h₃.and (hgain.and (RecordedPathTests.ready W φ m g hh hb hδ hu hT)))).exists
  rw [← hb₂] at hgain hready
  obtain ⟨J,hh',hs₀,hgain,⟨hprice,hworks⟩,hlarge,hA'⟩ := ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually
    (hJ.and (hgain.and (hready.and
      ((eventually_gt_atTop (Method.Half.threshold φ 2 B (3*b.B))).and
      (large_height φ (rateAt l) s.half.beta (3*b.B))))))).exists
  obtain ⟨e,hehalf,_⟩ := hhalf J
  obtain ⟨hA,hJ',⟨f,hf⟩,hcontrol⟩ := hs₀
  obtain ⟨a,har,ha'⟩ := hh' f hf
  have hb' : 2*d.s.β ≤ 1 := by linarith only [hu]
  obtain ⟨k,⟨w,hs₀,hq⟩,⟨ht,hk₀⟩,hs₁⟩ := (ha'.and_eventually
    (hcontrol.and (Batch.signal_reached a har hb' u (hg s m hd) b hJ' hprice (hgain a)))).exists
  let p := w.canonical
  have hw := hs₁ p f hf hs₀
  have hmnt := fun v => hw.mounted v hf hA hb' ht hk₀
  obtain ⟨q,align,hpath⟩ := hq hw hmnt
  let y := p.laid (q.dimensions α hL)
  let v := p.mount f ((rateAt l).height φ d.s.β J) y
  obtain ⟨hcont,hstart⟩ := hw.laid w.canonical_standard (q.dimensions α hL) hf hA hb' ht hk₀
  have he := hw.continues y
  have hist := he.shooting hf hA hb' ht hk₀
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hfacet := hpath.facet hcont hstart hprice hworks rfl hd hseed hA' hist hT hB
    g hK hk' hm hh hh₀ hehalf (hr.trans_le hs) hs' ha (hmnt y).centers hlarge hJ'.le
  have hcubic := hfacet.cubic g hh hb hδ hu hT ha.normalized hclip₆₄ hh₀
  have harch := hcubic.archived hcont hstart hprice hworks rfl hd hseed hA' hist hT hB
    g hK hk' hm hh hh₀ hehalf (hr.trans_le hs) hs' ha (hmnt y).centers hlarge hJ'.le
  have hx := harch.mounted hcont hstart hprice hworks rfl hd hseed hA' hist hT hB
    g hK hk' hm hh hh₀ hehalf (hr.trans_le hs) hs' ha (hmnt y).centers hlarge hJ'.le hδ hu hscarce
  have hw' := hx.core he (hmnt y).centers hL hd hseed hlarge hA'
    hist hT hB g hK hk' hm hh hh₀ hehalf hJ'.le
    (hr.trans_le hs) hs' ha
  exact ⟨v.guarded,hw'.resolve hT hp hs hB ha hd hK hk'
    hta hta g hm (hm₁ K hm) (hm₁ K hm) hL (hr.trans_le hs) hs' hh ha hh₀ hf hehalf hseed hJ'.le hA
    (by linarith only [hu]) ht hk₀⟩

theorem FocusedMotionFamily.observations (h : FocusedMotionFamily φ W u) (hT : TalentiSharpSobolev4) :
    FixedObservationFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  have he : ∀ᶠ β in 𝓝[>] (0:ℝ), β ≤ 1/100000000 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/100000000))
  refine ⟨ρ,hρ,(hh.and_eventually he).mono ?_⟩
  rintro β ⟨⟨α,d,rfl,hp,hs,hr,h⟩,hu⟩
  exact h.observations hT hp hs hρ hr hu

end Critical.Trajectory.Chart

namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance focusChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_focused_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.FocusedMotionFamily φ W u) : Theorem11 φ W u :=
  (h.observations hT).result

theorem critical_window_focused_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.FocusedMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_focused_motion hT h).family

theorem theorem_1_1_from_focused_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.FocusedMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_focused_motion hT h).change_noise V

end Critical
