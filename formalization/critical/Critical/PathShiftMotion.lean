import Critical.ShiftInputs
import Critical.TransitEndResolve

/-! Assembly from actual measurements on the mass segments at
both observation horizons. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance shiftPathChartResultInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

variable {φ W u d} [StandardBorelSpace Ω] [Nonempty Ω]

theorem SelectedMotionInputs.observations (h : SelectedMotionInputs φ W u d)
    (hT : TalentiSharpSobolev4) (hp : 63 ≤ d.power) (hs : ρ ≤ α)
    (hr : 0 < ρ) (hs' : 20*α ≤ 1) (hu : d.s.β ≤ 1/100000000) :
    ∃ (q : Chart) (p : q.FixedObservations φ W u ρ), p.d.s.β = d.s.β := by
  have hL : (0:ℝ) < 2 := by norm_num
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hclip₆₄,hB,hseed,hseed',hc,hv⟩ := (h.and_eventually
    ((Alarm.OffBall.clipping W φ (by norm_num : (0:ℝ) ≤ 64)).and ((fixed_range φ W d hL.le hp).and
      ((seed_range (β := d.s.β/2) φ (Seed.copy W 0) hL.le).and
      ((seed_range (β := d.s.β) φ (Seed.copy W 0) hL.le).and
      ((Alarm.OffBall.clipping W φ hH).and (calibrate_closed W φ u hu hT))))))).exists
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
  obtain ⟨a,hta,hm₁⟩ := h₁ (Outer.threshold φ + 1)
  obtain ⟨R,hR,⟨b,hb₁,hb₂,hb₃,hb₄,hJ⟩,hready⟩ := (hruns.and_eventually
    (h₃.and (RecordedPathTests.ready W φ m g hh hb hδ hu hT))).exists
  rw [← hb₂] at hready
  obtain ⟨J,hh',hs₀,⟨hprice,hworks⟩,hlarge,hA',h₀,h₁',hsize⟩ := ((hR b hb₁ hb₂ hb₃ hb₄).and_eventually
    (hJ.and (hready.and
      ((eventually_gt_atTop (Method.Half.threshold φ 2 B (3*b.B))).and
      ((large_height φ (rateAt l) s.half.beta (3*b.B)).and
      ((eventually_gt_atTop (Method.Half.threshold φ 2 B ((3/2)*b.B)+1)).and
        ((large_height φ (rateAt l) s.half.beta (2*b.B)).and
          (large_height φ (rateAt l) s.beta (2*b.B))))))))).exists
  obtain ⟨e,hehalf,_⟩ := hhalf J
  obtain ⟨hA,hJ',⟨f,hf⟩,hcontrol⟩ := hs₀
  have hb' : 2*d.s.β ≤ 1 := by linarith only [hu]
  obtain ⟨k,⟨r,w,z,hw,hpath⟩,ht,hk₀⟩ := ((hh' f hf).and_eventually hcontrol).exists
  let p := w.canonical
  let A := (rateAt l).height φ d.s.β J
  let v := p.installed f A z J
  have hmnt := fun v => hw.mounted v hf hA hb' ht hk₀
  have hist := (hw.continues (p.stamped f A z J)).shooting hf hA hb' ht hk₀
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hrange := Method.Half.range hehalf hseed hd h₁'
  have data : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) (rateAt l) e (|m.badRate|+12) :=
    ⟨hd,hseed,h₁',hehalf,hrange.bounds (by norm_num) hb g (by positivity) hh₀ hT hh hK hk' hm⟩
  exact ⟨v.guarded,p.direct_resolve f A z hpath hf hmnt hist data
    (by linarith only [h₀]) hJ'.le (hb₃.trans hJ'.le) hT hp hs hB ha hK hk'
    hta (hm₁ K hm) g hh hδ hu hclip₆₄ hh₀ (hscarce J) hsize (hr.trans_le hs) hs'⟩

theorem SelectedMotionFamily.observations (h : SelectedMotionFamily φ W u) (hT : TalentiSharpSobolev4) :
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
local instance shiftPathChartResultTopInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)


variable {φ W u} [StandardBorelSpace Ω] [Nonempty Ω]

theorem theorem_1_1_shift_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ShiftMotionFamily φ W u) : Theorem11 φ W u :=
  ((h.selected hT).observations hT).result

theorem critical_window_shift_motion (hT : TalentiSharpSobolev4)
    (h : Trajectory.Chart.ShiftMotionFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := (theorem_1_1_shift_motion hT h).family

theorem theorem_1_1_from_shift_motion {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} (V : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Y))
    (hT : TalentiSharpSobolev4) (h : Trajectory.Chart.ShiftMotionFamily φ W u) :
    Theorem11 φ V u := (theorem_1_1_shift_motion hT h).change_noise V

end Critical
