import Critical.SpatialKernelFinal
import Critical.StripAllInward

/-! The prefix may be chosen at the already closed radial rate.
The same prefix gives trust at each previous face and the bounded
number of exceptional scales needed at an integer switch. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}



open Method.Vary Reset

theorem all_scarce (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hc : Clipping Wn φ 64 B)
    (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ J : ℝ, ScarceAt Wn φ m L B J ((rateAt l).height φ β J) := by
  obtain ⟨K,hK,hm,hk⟩ := alarm_budget q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_closed Wn φ m L hl d hb hT] with l he
  intro J
  obtain ⟨e,h,_⟩ := he J
  exact scarcity h hl hb d hc hT hh hK hk' hm

theorem all_incoming (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (d : Family m) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hd : β ≤ 10*q.δ) (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ B in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop,
      ∀ᶠ N in atTop, IncomingFacts Wn φ m B J R N := by
  filter_upwards [Gauge.exists_large (β := β) Wn φ,
    OffBall.clipping Wn φ (by norm_num : (0:ℝ) ≤ 64),eventually_gt_atTop (0:ℝ)]
    with B hg hc hb
  obtain ⟨l,he,hi⟩ := ((all_scarce Wn φ m 2 (by norm_num) d hh hb hc hδ hu hT).and
    (all_inward Wn φ m 2 (by norm_num) d hh hb hδ hu hT)).exists
  filter_upwards [hi,eventually_gt_atTop (0:ℝ)] with R hR hr
  filter_upwards [hR,Vary.large_height φ (rateAt l) q.beta (2*R)] with J hJ ha
  have hs := (he J).scarce
  refine Reset.incoming (rateAt l) hr (by linarith only [ha,hr]) (hg q m hd) ?_ hs.physical hs.fixed
  filter_upwards [hJ] with M hm
  intro s x hx
  exact (hm _ (s.at_length x) (s.valid hx)).reliable

end Critical.Shield.Spatial
