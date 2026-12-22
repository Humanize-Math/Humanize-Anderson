import PaperAlignment.VaryEndpointCubic
import PaperAlignment.VaryLaunchGrid
import PaperAlignment.VaryEntrancePass
import Critical.TransitGateActual
import Critical.AlarmAlignUniform
import Critical.ReadInputs

/-! Simultaneous choice of the clipping, short scale and expansion witnesses
for genuine moving matrices. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance openingSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary


open Method.Vary.MatrixStart Shooting
variable {φ W u d} [StandardBorelSpace Ω] [Nonempty Ω]
  {x : ℕ → VaryEndpoint.Frame}

theorem OpeningInputs.stages
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (h : OpeningInputs φ W u d atTop x)
    (hu : d.s.β ≤ 1/100000000) (hp : 63 ≤ d.power) (hT : TalentiSharpSobolev4) :
    ∃ (s : Seed.Plan d.s.β) (m : Method s.setup) (B J A : ℝ) (b : MassBox φ) (r : Rules),
      LensWindow W φ m B J b.B α r ∧
      (∀ U : ℝ, 0 < U → ∀ᶠ n in atTop, ∀ {k} (p : Walk W m B (x n) b k),
        p.Control J A (|u|+1) r → p.Wide U A 1 ∧ p.Inspect U A J 1) ∧
      ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k,
        p.Control J A (|u|+1) r := by
  have hL : (0:ℝ) < 2 := by norm_num
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hclip₆₄,hB,hseed,hc⟩ := (h.and_eventually
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and ((fixed_range φ W d hL.le hp).and
      ((seed_range (β := d.s.β/2) φ (Seed.copy W 0) hL.le).and
        (Alarm.OffBall.clipping W φ hH))))).exists
  have hb := hB.positive
  obtain ⟨K,hK,hm,hm',hk⟩ := extended_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hruns,hscarce,hhalf⟩ := (ht.and_eventually
    ((Spatial.all_scarce W φ m 2 (by norm_num) g hh hb hclip₆₄ hδ hu hT).and
      (uniform_closed W φ m.half 2 (by norm_num) g.half hb hT))).exists
  have hwindows := gate_windows g hh hb hd hδ hu hT hclip₆₄ hseed
  have huniform := Gauge.uniform W φ m g hh hb hδ hu hT
  obtain ⟨_,⟨b,_,hr,_,_,hJ⟩,hwin,huni⟩ := (hruns.and_eventually (hwindows.and huniform)).exists
  rw [←hr] at hwin huni
  obtain ⟨J,hj,h₁',hsize,hprice,hM,hwin',huni'⟩ := (hJ.and_eventually
    ((large_height φ (rateAt l) s.half.beta (2*b.B)).and
      ((large_height φ (rateAt l) s.beta (2*b.B)).and
      ((eventually_gt_atTop (massPrice φ B b.B)).and
      ((eventually_gt_atTop b.M).and (hwin.and huni)))))).exists
  obtain ⟨e,hehalf,_⟩ := hhalf J
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hrange := Method.Half.range hehalf hseed hd h₁'
  have hs := hrange.bounds (by norm_num) hb g (by positivity) hh₀ hT hh hK hk' hm
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) (rateAt l) e (|m.badRate|+12) :=
    ⟨hd,hseed,h₁',hehalf,hs⟩
  obtain ⟨a,_,hδa,_,_,_,⟨a₁,heq⟩,hgain,hl,_,hwalk⟩ := hj 1
  let v := observe W φ m B J b.B a
  have hrays : ∀ᶠ N in atTop, GateRays W φ m B J b.B N v := by
    filter_upwards [gate_rays W φ m B J b.B] with N hN
    unfold v
    rw [heq]
    exact hN a₁
  have hg := gate_gauges m hd hB.seeds
  have hworks : ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Works J b.B :=
    huni'.mono fun _ hv w => (hv w).1
  have hstage := gate_stage v (show v.δ < 1/4 by change a.δ < _; linarith only [hδa])
    (by linarith only [hu]) hd (b.pos.2.1.trans hM) b.pos.1 hprice hg hgain hworks
    hwin' hrays (|u|+1)
  exact ⟨s,m,B,J,_,b,v,hl,fun _ hU => Walk.first_pass hU hb ha.normalized hd hB.seeds data
    (by linarith only [b.pos.1]) hsize hM hstage hw,hwalk⟩

end Critical.Trajectory.Chart
