import Critical.TransitMomentQuarter
import Critical.ResetResults
import Critical.SpatialRead
import Critical.SpatialScarcity
import Critical.SpatialKernelGauge


noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance flatResetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open Topology
variable {rates : Contact.Rates} {R : ℝ} 

theorem prepared_of_inward (hG : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hsc : Shield.Spatial.ScarceAt W φ m 2 B J (rates.height φ β J))
    (hg : ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m,
      a.i.length = N → AdmissibleRecord W φ q m 2 B J a → Inward a P R (rates.height φ β J)) :
    ∀ᶠ M in atTop, Available W φ m B J (rates.height φ β J) M := by
  have hc := hsc.scarce.physical
  have hf := hsc.scarce.fixed
  have h : ∀ᶠ M in atTop, ∀ (s : Gauge W φ m B M) {x},
      Trajectory.Body.Safe β J M x → Reliable (s.sample x) P (rates.height φ β J) := by
    filter_upwards [hg] with M hm s x hx
    exact (hm _ (s.at_length x) (s.valid hx)).reliable
  have hlim : Tendsto (fun M => 1 / Real.sqrt M) atTop (𝓝 (0:ℝ)) := by
    have hs : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop.2 (fun r => ?_)
      filter_upwards [eventually_ge_atTop (r^2)] with t ht
      exact Real.le_sqrt_of_sq_le ht
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hs
  filter_upwards [hG,h,hc.estimate,hf.estimate,
    hlim.eventually (ge_mem_nhds (show (0:ℝ) < β/256 by have := q.beta; positivity)),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))]
    with M hg hr hb hfixed hsmall hφ
  refine ⟨hsmall,hg,hr,?_,?_⟩
  · intro s x hx
    apply MeanPath.initial_below (s.valid hx) _ rates
    rwa [s.at_length]
  · intro s x i t hx he hp hn y hy
    exact ⟨hb s hx he hp hn y hy,hfixed s hx he hp hn y hy⟩

open Alarm.OffBall.Source.Scan

theorem prepared_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : OffBall.Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (R : ℝ) :
    ∀ᶠ J in atTop, ∃ R₀ : ℝ, 10*R ≤ R₀ ∧ ∀ᶠ M in atTop, Available W φ m B J R₀ M := by
  obtain ⟨K,hK,hm,hk⟩ := Gauge.fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hl,hi⟩ := ((uniform_closed W φ m 2 (by norm_num) d hB hT).and
    (Gauge.all_inward_quarter W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  obtain ⟨T,ht⟩ := hi.exists
  filter_upwards [ht,large_height φ (rateAt l) q.beta (3*|R|)] with J hJ ha
  obtain ⟨e,h,_⟩ := hl J
  have hs := Shield.Spatial.scarcity h (by norm_num) hB d hc hT hh hK hk' hm
  exact ⟨_,by linarith only [ha,le_abs_self R,abs_nonneg R],prepared_of_inward hg hs hJ⟩

end Critical.Shield.Reset
