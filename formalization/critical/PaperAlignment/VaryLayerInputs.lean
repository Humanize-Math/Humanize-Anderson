import PaperAlignment.VaryLayerBand

/-! Simultaneous construction of the physical terminal trace and all
coarse traces, after fixing the desired Sobolev exponent. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance varyLayerInputsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

open Method Method.MeanPath Method.Vary Method.Vary.MatrixStart Shooting
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u : ℝ} {j : ℕ}
  [StandardBorelSpace Ω] [Nonempty Ω] {x : ℕ → VaryEndpoint.Frame}

open Alarm.Selection


theorem MatrixInputs.layers
    {α t : ℝ} {d : LocalPlan (α/2)}
    {c : ℕ → ℝ} {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hw₁ : FourierForm.Bounded w) (hw₂ : FourierForm.flip w = w) (hε : 0 < ε)
    (htest : ∀ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w)
    (h : MatrixInputs φ W u d atTop x) (hα : 0 < α) (hα' : 20*α ≤ 1)
    (hu : d.s.β ≤ 1/100000000) (hT : TalentiSharpSobolev4)
    (hsmall : 4*(12*d.s.β) < 2*t*(α/64)) (hβ : d.s.β ≤ α/2) :
    Nonempty (VaryEndpoint.LayerBounds (fun n => (x n).law φ W (c n)) t
      (fun n => (x n).i.last)) := by
  have hL : (0:ℝ) < 2 := by norm_num
  obtain ⟨H,hH,h⟩ := h
  obtain ⟨B,⟨s,m,hd,hδ,⟨g⟩,hh,ha,hclip,ht⟩,hLays,hb,hseed,hc,hexit⟩ := (h.and_eventually
    ((allowed_layers W φ d.s.β).and ((eventually_gt_atTop (0:ℝ)).and
      ((seed_range (β := d.s.β/2) φ (Seed.copy W 0) hL.le).and
        ((Alarm.OffBall.clipping W φ hH).and (exit_range φ W (d.s.β/2/2))))))).exists
  obtain ⟨K,hK,hm,hm',hk⟩ := extended_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨l,hruns,hquart,hhalf⟩ := (ht.and_eventually
    ((uniform_closed W φ m.half.half 2 (by norm_num) g.half.half hb hT).and
      (uniform_closed W φ m.half 2 (by norm_num) g.half hb hT))).exists
  obtain ⟨a₀,hta,hm₁⟩ := hquart (Outer.threshold φ + 1)
  obtain ⟨R,⟨b,hb₁,hb₂,_,_,hJ⟩,hbox⟩ := (hruns.and_eventually
    (Batch.scan_size φ d.s.β (rateAt l) hb)).exists
  obtain ⟨hwide,hscan⟩ := hbox b hb₁ hb₂
  obtain ⟨J,hj,hJ',h₁',hsize⟩ := (hJ.and_eventually
    ((eventually_gt_atTop b.M).and ((large_height φ (rateAt l) s.half.beta (2*b.B)).and
      (large_height φ (rateAt l) s.beta (2*b.B))))).exists
  obtain ⟨e,hehalf,_⟩ := hhalf J
  have hh₀ : Alarm.OffBall.Clipping W φ (|m.badRate|+12) B := by
    obtain ⟨T,ht'⟩ := hc
    exact ⟨T,fun i hi hg => (ht' i hi hg).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hclip,Gauge.crudePrice_ge m]) i.length_pos.le))⟩
  have hrange := Method.Half.range hehalf hseed hd h₁'
  have hs := hrange.bounds (by norm_num) hb g (by positivity) hh₀ hT hh hK hk' hm
  obtain ⟨a,_,_,_,_,_,hl,_,hwalk⟩ := hj 1
  obtain ⟨t',a',ht'⟩ := hta.survey (by norm_num) hb g.half.half hh hK hk' (hm₁ K hm')
  have hd' : d.s.β/2/2 ≤ 10*s.half.half.δ := by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [s.beta,hd]
  have hactive := meter_active hb hd' ha.half.half hexit ht' hT hw₁ hw₂ (half_pos hε)
  have hwide' : 6*b.B ≤ (rateAt l).height φ d.s.β J := by
    linarith only [hsize,b.pos.1]
  have hread := read_on m (observe W φ m B J b.B a) B J (|u|+1) b.pos.1
    (by linarith only [hu]) hwide' hscan.1 g.profiles hactive
  obtain ⟨D,k,htuned⟩ := layer_roots hw hw₁ hw₂ hε htest hα hα' hJ' hwide
    (show 5*b.B < 4*(2*b.B) from by linarith only [b.pos.1]) hl hread hwalk
  exact layer_bounds hw hsmall hα hβ (hLays m ha hs) htuned

end Critical.Trajectory.Chart
