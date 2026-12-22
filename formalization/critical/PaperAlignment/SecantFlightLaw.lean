import PaperAlignment.CommonSegmentInitial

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
local instance secantFlightLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → Modes.Sample X} {c : ℝ → Modes.Sample Y} {d : ℝ → Modes.Sample S}
  {H C R A B : ℝ}

namespace TapeCurve
variable (h : TapeCurve f b d) (k : TapeCurve g c d)
    (law : IdentDistrib f g μ ν) (hg : Function.Surjective g)
    (hc : Regular c t a M H C) (hr : r ∈ Ioo (0:ℝ) 1)
include h k law hg hc hr

theorem response_law (hs : SegmentSafe (c r) t a m R) :
    N • tangent (reading μ N t (b r) m) (measuredShift μ N t a (b r) (pulse b t a r) m) =
    N • tangent (reading ν N t (c r) m) (measuredShift ν N t a (c r) (pulse c t a r) m) := by
  have hs₀ := k.segment hg hs
  have he := hs₀.endPoint
  have hp := k.marked hg hc hr
  have ho (i : I) : SharedReadout f g (ordinary (b r) t m i) (ordinary (c r) t m i) :=
    ⟨_,he.segment_ordinary_meas i,fun x => by simp only [ordinary,h.inverse],
      fun y => by simp only [ordinary,k.inverse]⟩
  have ht (i : I) : SharedReadout f g (tangentEntry (b r) t a (pulse b t a r) m i)
      (tangentEntry (c r) t a (pulse c t a r) m i) := by
    have hm : Measurable (tangentEntry (d r) t a (pulse d t a r) m i) := by
      simpa only [segmentAt_one] using
        (hs₀.tangentMom hp i).meas 1 (right_mem_Icc.mpr zero_le_one)
    exact ⟨_,hm,fun x => by simp only [tangentEntry,moved,h.inverse,h.mark],
      fun y => by simp only [tangentEntry,moved,k.inverse,k.mark]⟩
  have hdr (i : I) : Moment.drift μ (ordinary (b r) t m i) (tangentEntry (b r) t a (pulse b t a r) m i) =
      Moment.drift ν (ordinary (c r) t m i) (tangentEntry (c r) t a (pulse c t a r) m i) := by
    rw [Moment.drift,Moment.drift,integral_const_mul,integral_const_mul,
      (((ho i).mul (ht i)).law law).integral_eq,((ht i).law law).integral_eq,((ho i).law law).integral_eq]
  rw [reading,reading,SharedReadout.reading law ho,measuredShift,measuredShift,shift,shift,
    hdr 0,SharedReadout.means law ht]

end TapeCurve
end Critical.LinearFlow.Meter
