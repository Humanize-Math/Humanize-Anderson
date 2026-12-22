import PaperAlignment.CommonSegmentCosine
import PaperAlignment.CommonSegmentJoined
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentWindowOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ξ : ℝ}

structure SegmentBandBounds (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (N A B : ℝ) : Prop where
  positive : 0 ≤ A
  nonnegative : 0 ≤ B
  high : t ≤ 1
  joined : ∀ s ∈ Ioo (0:ℝ) 1, SegmentSignedJoined μ d t a m P s (A/N) (B/N)
  low : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (ordinary d t (segmentAt a m s)) k| ≤ A
  lowMark : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j k, Switched i j k →
    t*|mean μ (tangentEntry d t a P (segmentAt a m s)) k| ≤ B
  second : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j,
    Oscillation i j (shell μ (vector d t (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t A A ∨
    |cosine (mean μ (segmentEnergy d t a m s)) i j| ≤ ‖a-m‖*shellPrice A A
  marked : ∀ s ∈ Ioo (0:ℝ) 1, ∀ i j, Oscillation i j
    (shell μ (markedVector d t a P (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t B B ∨
    |cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j| ≤ ‖a-m‖*(2*shellPrice B B)

namespace SegmentBandBounds
variable (h : SegmentBandBounds μ d t a m P N A B) (g : SegmentSafe d t a m M) (p : Mark P)
  (hn : 0 < N) (ha : shellConstant*A ≤ D*N^ξ) (hb : shellConstant*B ≤ D*N^(2*ξ)*(W/N))

include h g p hn ha in
theorem covariance (hs : s ∈ Ioo (0:ℝ) 1) :
    |2*cov μ (segmentEnergy d t a m s 0) (ordinary d t (segmentAt a m s) 0)| ≤ firstCost D N ξ (a-m)/N := by
  refine (g.signed_joined p h.high (Ioo_subset_Icc_self hs) (div_nonneg h.positive hn.le)
    (div_nonneg h.nonnegative hn.le) (h.joined s hs)).1.trans ?_
  have hh : 2*jetPrice*A ≤ D*N^ξ := by
    refine le_trans ?_ ha
    unfold shellConstant
    exact mul_le_mul_of_nonneg_right (by linarith only [jetPrice_nonneg]) h.positive
  unfold firstCost
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (a-m))]

include h g p hn hb in
theorem mixed (hs : s ∈ Ioo (0:ℝ) 1) :
    |2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0) +
      2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0)| ≤
        mixedCost D N ξ W (a-m)/N := by
  refine (g.signed_joined p h.high (Ioo_subset_Icc_self hs) (div_nonneg h.positive hn.le)
    (div_nonneg h.nonnegative hn.le) (h.joined s hs)).2.trans ?_
  have hh : 6*jetPrice*B ≤ D*N^(2*ξ)*(W/N) := by
    refine le_trans ?_ hb
    unfold shellConstant
    exact mul_le_mul_of_nonneg_right (by linarith) h.nonnegative
  unfold mixedCost
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  linarith only [mul_le_mul_of_nonneg_right hh (norm_nonneg (a-m))]

include h g ha in
theorem kinetic (hs : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4) :
    |cosine (mean μ (remainder (a-m) (segmentFree t a m) (fun u => ordinary d t (segmentAt a m u))
      (segmentEnergy d t a m) s)) i j| ≤ firstCost D N ξ (a-m)/2 := by
  have hu := Ioo_subset_Icc_self hs
  have hc : |cosine (mean μ (segmentEnergy d t a m s)) i j| ≤ ‖a-m‖*shellPrice A A := by
    rcases h.second s hs i j with hh|hh
    · exact hh.segment_charge g.origin.positive h.high g.origin.small g.endPoint.small hu
        h.positive h.positive (g.energy_sum μ hu i j)
    exact hh
  refine (segment_projected_charge g.origin.positive g.origin.small g.endPoint.small hu
    (fun k => (g.ordinaryMom k).int hu) (fun k => (g.energyMom k).int hu)
    (h.low s hs i j) hc).trans ?_
  have he : 2*(1024*A+shellPrice A A) ≤ D*N^ξ := by
    refine le_trans ?_ ha
    unfold shellPrice shellConstant
    linarith only [h.positive,mul_nonneg jetPrice_nonneg h.positive]
  unfold firstCost
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (a-m))]

include h g p hb in
theorem difference (hs : s ∈ Ioo (0:ℝ) 1) (i j : Fin 4) :
    |cosine (mean μ (remainder (a-m) (segmentFree t a m) (fun u => tangentEntry d t a P (segmentAt a m u))
      (segmentMarkedEnergy d t a m P) s)) i j| ≤ mixedCost D N ξ W (a-m)/2 := by
  have hu := Ioo_subset_Icc_self hs
  refine le_trans (b:=‖a-m‖*(1024*B+2*shellPrice B B)) ?_ ?_
  · rcases h.marked s hs i j with hh|hh
    · exact g.mixed_charge p h.high hu h.nonnegative h.nonnegative hh (h.lowMark s hs i j)
    exact segment_projected_charge g.origin.positive g.origin.small g.endPoint.small hu
      (fun k => (g.tangentMom p k).int hu) (fun k => (g.markedEnergyMom p k).int hu)
      (h.lowMark s hs i j) hh
  have he : 2*(1024*B+2*shellPrice B B) ≤ D*N^(2*ξ)*(W/N) := by
    refine le_trans ?_ hb
    unfold shellPrice shellConstant
    linarith only [h.nonnegative,mul_nonneg jetPrice_nonneg h.nonnegative]
  unfold mixedCost
  linarith only [mul_le_mul_of_nonneg_right he (norm_nonneg (a-m))]

end SegmentBandBounds
end Critical.LinearFlow.Meter
