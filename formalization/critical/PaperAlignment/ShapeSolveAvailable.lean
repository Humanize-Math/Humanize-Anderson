import PaperAlignment.ShapeChordMesh
import PaperAlignment.ShapeSolveCap
import PaperAlignment.ShapeAlarmInterior

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance solveAvailableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open Topology
variable {rates : Contact.Rates} {R : ℝ} 

open TwoLoop.Return.FinitePart (segment)
open Alarm.OffBall Method.Vary
open Method.Vary.Gauge.Room (segmentD)
variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem segment_available (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : OffBall.SegmentClipping W φ ψ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M)) (J : ℝ) :
    ∀ᶠ R in atTop, ∀ᶠ M in atTop,
      ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
        Available W (segment φ ψ tₛ htₛ) m B J (5*(3*R)) M := by
  obtain ⟨l,hc',hi⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) d hB hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  let V := J+((segmentD φ ψ)^2+J)/β
  have hlim : Tendsto (fun M => 1 / Real.sqrt M) atTop (𝓝 (0:ℝ)) := by
    have hs : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop.2 (fun r => ?_)
      filter_upwards [eventually_ge_atTop (r^2)] with t ht
      exact Real.le_sqrt_of_sq_le ht
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hi,
    eventually_gt_atTop (0:ℝ),eventually_gt_atTop V] with R hir hr hv
  obtain ⟨e,he⟩ := hc' J (5*(3*R))
  have hs := Spatial.Deep.segment_scarcity (ζ₀:=⟨1,le_rfl⟩) he (by norm_num) hB d
    (by simpa using hc) hT hh hK hk' hm
  have hi' := hir J (5*(3*R)) (by change 6*(2*R) ≤ _;linarith only [hr])
  filter_upwards [hg,hi',Spatial.segment_local_bounds hs,
    hlim.eventually (ge_mem_nhds (show (0:ℝ) < β/256 by have := q.beta; positivity)),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(max φ.radius ψ.radius+3)))]
    with M hg hr hb hsmall hφ tₛ htₛ
  obtain ⟨F⟩ := hg
  refine ⟨hsmall,⟨F.chart tₛ htₛ⟩,?_,?_,hb htₛ⟩
  · intro s x hx
    exact (hr htₛ _ (s.at_length x) (s.valid hx)).reliable
  intro s x hx
  exact segment_initial htₛ (s.valid hx) (by rwa [s.at_length])
    (by change V < 5*(3*R);linarith)

end Critical.Shield.Reset
end
