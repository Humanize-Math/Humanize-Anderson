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
local instance commonSegmentFinalLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {b : ℝ → Modes.Sample X} {c : ℝ → Modes.Sample Y} {d : ℝ → Modes.Sample S}
  {H C R A B : ℝ}

namespace TapeCurve
variable (h : TapeCurve f b d) (k : TapeCurve g c d)
    (law : IdentDistrib f g μ ν) (hg : Function.Surjective g)
    (hc : Regular c t a M H C) (hr : r ∈ Ioo (0:ℝ) 1)
include h k law hg hc hr

theorem transfer_finish {L : Coordinates.Kinetic}
    (hv : Finish μ (b r) t a L (pulse b t a r) W N D A B) :
    Finish ν (c r) t a L (pulse c t a r) W N D A B := by
  have he := k.secure hg (hc.safe _ (Ioo_subset_Icc_self hr)).origin
  have hp := k.marked hg hc hr
  have hs : SegmentSafe (d r) t a a M := by
    intro u _
    simp only [segmentAt,sub_self,smul_zero,add_zero]
    exact he
  have ho (i : I) : SharedReadout f g (ordinary (b r) t a i) (ordinary (c r) t a i) :=
    ⟨_,he.segment_ordinary_meas i,fun x => by simp only [ordinary,h.inverse],
      fun y => by simp only [ordinary,k.inverse]⟩
  have ht (i : I) : SharedReadout f g (tangentEntry (b r) t a (pulse b t a r) a i)
      (tangentEntry (c r) t a (pulse c t a r) a i) := by
    have hm : Measurable (tangentEntry (d r) t a (pulse d t a r) a i) := by
      simpa only [segmentAt,sub_self,smul_zero,add_zero] using
        (hs.tangentMom hp i).meas 0 (left_mem_Icc.mpr zero_le_one)
    exact ⟨_,hm,fun x => by simp only [tangentEntry,moved,h.inverse,h.mark],
      fun y => by simp only [tangentEntry,moved,k.inverse,k.mark]⟩
  have hj : SharedReadout f g (jetEnergy (b r) t a L) (jetEnergy (c r) t a L) := by
    have hm : Measurable (jetEnergy (d r) t a L) := by
      let E : OpMoment (fun _ (_ : S) => screenJet t a L) := OpMoment.fixed continuousOn_const
      simpa only [segmentAt,sub_self,smul_zero,add_zero,jetEnergy,quadratic] using
        (Envelope.scalar (hs.vectorMom 0) (E.act (hs.vectorMom 0))).meas 0
          (left_mem_Icc.mpr zero_le_one)
    exact ⟨_,hm,fun x => by simp only [jetEnergy,vector,h.inverse],
      fun y => by simp only [jetEnergy,vector,k.inverse]⟩
  obtain ⟨h₁,h₂⟩ := h.profile k law hg hc hr L (W/N)
  refine ⟨?_,?_,?_,?_,?_,?_,hv.direction⟩
  · rw [reading,← SharedReadout.reading law ho]
    exact hv.measured
  · rw [← h₁]
    exact hv.model
  · rw [← SharedReadout.means law ho]
    exact hv.mean
  · rw [← (ho 0).covariance hj law]
    exact hv.connected
  · rw [← SharedReadout.means law ht]
    exact hv.marked
  rw [← h₂]
  exact hv.capacity

end TapeCurve
#print axioms TapeCurve.transfer_finish
end Critical.LinearFlow.Meter
