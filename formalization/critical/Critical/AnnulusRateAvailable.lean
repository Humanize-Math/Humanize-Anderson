import Critical.ResetResults
import Critical.SpatialRead
import Critical.SpatialScarcity
import Critical.SpatialKernelGauge


noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance annularRateAvailableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem available_inward (hG : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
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

theorem availability (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hc : OffBall.Clipping W φ 64 B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ R₀ : ℝ, 10*R < R₀ ∧
      ∀ᶠ M in atTop, Available W φ m B (2*J) R₀ M := by
  obtain ⟨l,hsc,hi⟩ := ((Shield.Spatial.all_scarce W φ m 2 (by norm_num) d hh hB hc hδ hu hT).and
    (all_inward W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  have h₂ := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [hi,eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [h₂.eventually hR,h₂.eventually (large_height φ (rateAt l) q.beta (3*R))]
    with J hJ ha
  exact ⟨_,lt_of_lt_of_le (by linarith only [hr]) ha,available_inward hg (hsc (2*J)) hJ⟩

end Critical.Shield.Reset

