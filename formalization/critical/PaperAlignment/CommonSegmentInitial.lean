import PaperAlignment.CommonSegmentBandLaw

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open ProbabilityTheory Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace NNReal
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "I" => Grid 4
variable {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  {f : X → S} {g : Y → S}
  {μ : Measure X} {ν : Measure Y}
  {N M D W ξ t r : ℝ} {a m : Coordinates.Kinetic}

attribute [local instance] Critical.fourier_separable
local instance commonSegmentInitialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → Modes.Sample X} {c : ℝ → Modes.Sample Y} {d : ℝ → Modes.Sample S}
  {H C R A B : ℝ}

theorem Secure.segment_ordinary_meas {d₀ : Modes.Sample S} (h : Secure d₀ t a M) (k : I) :
    Measurable (ordinary d₀ t a k) := by
  let e := torusOperatorMode 1 k
  let p := refSum t a k
  let E : Moment 0 1 (fun _ (_ : S) => p) := Envelope.fixed continuousOn_const
  exact (Envelope.sub ((h.frozen.scalar e).scale (p^2)) E).meas 0 (left_mem_Icc.mpr zero_le_one)

theorem Secure.segment_observed_meas {d₀ : Modes.Sample S} (h : Secure d₀ t a M)
    (L : Coordinates.Kinetic) {P : S → Op} (hp : Mark P) (σ : ℝ) :
    Measurable (observed d₀ t a L P σ) := by
  let E : OpMoment (fun _ (_ : S) => screenJet t a L) := OpMoment.fixed continuousOn_const
  let F := (hp.envelope.scaled σ⁻¹).sub ((h.frozen.mul E).mul h.frozen)
  exact ((F.scalar (torusOperatorMode 1 0)).scale ((refSum t a 0)^2)).meas 0
    (left_mem_Icc.mpr zero_le_one)

namespace TapeCurve
variable (h : TapeCurve f b d) (k : TapeCurve g c d)
    (law : IdentDistrib f g μ ν) (hg : Function.Surjective g)
    (hc : Regular c t a M H C) (hr : r ∈ Ioo (0:ℝ) 1)
include h k law hg hc hr

theorem profile (L : Coordinates.Kinetic) (σ : ℝ) :
    primary μ (b r) t a = primary ν (c r) t a ∧
    velocity μ (b r) t a L (pulse b t a r) σ = velocity ν (c r) t a L (pulse c t a r) σ := by
  have he := k.secure hg (hc.safe _ (Ioo_subset_Icc_self hr)).origin
  have hp := k.marked hg hc hr
  have hv : SharedReadout f g (ordinary (b r) t a 0) (ordinary (c r) t a 0) :=
    ⟨_,he.segment_ordinary_meas 0,fun x => by simp only [ordinary,h.inverse],
      fun y => by simp only [ordinary,k.inverse]⟩
  have ht : SharedReadout f g (observed (b r) t a L (pulse b t a r) σ)
      (observed (c r) t a L (pulse c t a r) σ) :=
    ⟨_,he.segment_observed_meas L hp σ,fun x => by simp only [observed,motion,h.inverse,h.mark],
      fun y => by simp only [observed,motion,k.inverse,k.mark]⟩
  exact ⟨hv.covariance hv law,congrArg (fun z : ℝ => 2*z) (hv.covariance ht law)⟩

theorem transfer
    (hs : SegmentSafe (c r) t a m R)
    (hv : SegmentCumulants μ D N W ξ t a m (b r) (pulse b t a r)) :
    SegmentCumulants ν D N W ξ t a m (c r) (pulse c t a r) :=
  h.cumulants k law (k.segment hg hs) (k.marked hg hc hr) hv

theorem transfer_bands [IsProbabilityMeasure μ]
    (hs : SegmentSafe (c r) t a m R) (hf : Measurable f) (hn : 0 < N)
    (hv : SegmentBandBounds μ (b r) t a m (pulse b t a r) N A B) :
    SegmentBandBounds ν (c r) t a m (pulse c t a r) N A B :=
  h.bands k law hf (k.segment hg hs) (k.marked hg hc hr) hn hv

end TapeCurve
#print axioms TapeCurve.profile
end Critical.LinearFlow.Meter
