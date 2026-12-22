import PaperAlignment.CommonSegmentFactor
import PaperAlignment.CommonSegmentWindow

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

variable {b : ℝ → Modes.Sample X} {c : ℝ → Modes.Sample Y} {d : ℝ → Modes.Sample S}

namespace TapeCurve
variable (h : TapeCurve f b d)
include h

theorem restrict_segment (hs : SegmentSafe (d r) t a m M) :
    SegmentSafe (b r) t a m M := by
  intro u hu
  have he := hs u hu
  refine ⟨he.positive,he.small,he.amount,?_⟩
  intro x
  rw [← h r x]
  exact he.gap _

theorem restrict_mark (hf : Measurable f) (hp : Mark (pulse d t a r)) :
    Mark (pulse b t a r) := by
  rw [show pulse b t a r = pulse d t a r ∘ f from funext fun x => (h.mark _ _ _ _).symm]
  obtain ⟨J,hJ,hbound⟩ := hp.bounded
  exact ⟨fun x => hp.symmetric _,fun v => (hp.measurable v).comp hf,J,hJ,fun x => hbound _⟩

theorem bands [IsProbabilityMeasure μ] {A B : ℝ} (k : TapeCurve g c d)
    (law : IdentDistrib f g μ ν) (hf : Measurable f) (hs : SegmentSafe (d r) t a m M)
    (hp : Mark (pulse d t a r)) (hn : 0 < N)
    (hc : SegmentBandBounds μ (b r) t a m (pulse b t a r) N A B) :
    SegmentBandBounds ν (c r) t a m (pulse c t a r) N A B := by
  have hv (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : I) : SharedReadout f g
      (ordinary (b r) t (segmentAt a m u) i) (ordinary (c r) t (segmentAt a m u) i) :=
    ⟨_,(hs.ordinaryMom i).meas u hu,fun x => by simp only [ordinary,h.inverse],
      fun y => by simp only [ordinary,k.inverse]⟩
  have ht (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : I) : SharedReadout f g
      (tangentEntry (b r) t a (pulse b t a r) (segmentAt a m u) i)
      (tangentEntry (c r) t a (pulse c t a r) (segmentAt a m u) i) :=
    ⟨_,(hs.tangentMom hp i).meas u hu,fun x => by
      simp only [tangentEntry,moved,h.inverse,h.mark], fun y => by
      simp only [tangentEntry,moved,k.inverse,k.mark]⟩
  have hq (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : I) : SharedReadout f g
      (segmentEnergy (b r) t a m u i) (segmentEnergy (c r) t a m u i) :=
    ⟨_,(hs.energyMom i).meas u hu,fun x => by simp only [segmentEnergy,vector,h.inverse],
      fun y => by simp only [segmentEnergy,vector,k.inverse]⟩
  have hm (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : I) : SharedReadout f g
      (segmentMarkedEnergy (b r) t a m (pulse b t a r) u i)
      (segmentMarkedEnergy (c r) t a m (pulse c t a r) u i) :=
    ⟨_,(hs.markedEnergyMom hp i).meas u hu,fun x => by
      simp only [segmentMarkedEnergy,markedVector,vector,moved,h.inverse,h.mark], fun y => by
      simp only [segmentMarkedEnergy,markedVector,vector,moved,k.inverse,k.mark]⟩
  have hb := h.restrict_segment hs
  have hp' := h.restrict_mark hf hp
  refine ⟨hc.positive,hc.nonnegative,hc.high,?_,?_,?_,?_,?_⟩
  · intro u hu
    have hh := Ioo_subset_Icc_self hu
    right
    rw [← (hq _ hh 0).covariance (hv _ hh _) law,← (hm _ hh 0).covariance (hv _ hh _) law,
      ← (hq _ hh 0).covariance (ht _ hh _) law]
    exact hb.signed_joined hp' hc.high hh (div_nonneg hc.positive hn.le)
      (div_nonneg hc.nonnegative hn.le) (hc.joined u hu)
  · intro u hu
    rw [← SharedReadout.means law (hv _ (Ioo_subset_Icc_self hu))]
    exact hc.low _ hu
  · intro u hu
    rw [← SharedReadout.means law (ht _ (Ioo_subset_Icc_self hu))]
    exact hc.lowMark _ hu
  · intro u hu i j
    have hh := Ioo_subset_Icc_self hu
    right
    rw [← SharedReadout.means law (hq _ hh)]
    rcases hc.second u hu i j with he|he
    · exact he.segment_charge hs.origin.positive hc.high hs.origin.small hs.endPoint.small hh
        hc.positive hc.positive (hb.energy_sum μ hh i j)
    exact he
  intro u hu i j
  have hh := Ioo_subset_Icc_self hu
  right
  rw [← SharedReadout.means law (hm _ hh)]
  rcases hc.marked u hu i j with he|he
  · refine finite_test (hb.energy_mark_sum μ hp' hh i j) fun J => ?_
    rw [← Finset.mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_left_comm ‖a-m‖]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (he.segment_sum hs.origin.positive hc.high hs.origin.small hs.endPoint.small hh
        hc.nonnegative hc.nonnegative J)) zero_le_two
  exact he

end TapeCurve
#print axioms TapeCurve.bands
end Critical.LinearFlow.Meter
