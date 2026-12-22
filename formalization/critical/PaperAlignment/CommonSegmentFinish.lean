import PaperAlignment.CommonSegmentConnected
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentFinishSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentFinishOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

variable {ε ξ : ℝ}

namespace SegmentSafe
variable (h : SegmentSafe d t a m M)

include h in
theorem tangent_mem (hp : Mark P) (k : I) : MemLp (tangentEntry d t a P a k) 2 μ := by
  simpa only [segmentAt_zero] using (h.tangentMom hp k).memLp (μ := μ)
    (left_mem_Icc.mpr zero_le_one)

include h in
theorem jet_mem (L : Coordinates.Kinetic) : MemLp (jetEnergy d t a L) 2 μ := by
  let E : OpMoment (fun _ (_ : Ω) => screenJet t a L) := OpMoment.fixed continuousOn_const
  simpa only [segmentAt_zero,jetEnergy,quadratic] using
    (Envelope.scalar (h.vectorMom 0) (E.act (h.vectorMom 0))).memLp (μ := μ)
      (left_mem_Icc.mpr zero_le_one)

include h in
theorem velocity_diff (hw : 0 < W) (L : Coordinates.Kinetic) (hp : Mark P) :
    (measuredShift μ N t a d P a).1-W*velocity μ d t a L P (W/N) =
      W*(2*cov μ (ordinary d t a 0) (jetEnergy d t a L)) := by
  have he : observed d t a L P (W/N) =
      (fun z => (W/N)⁻¹*tangentEntry d t a P a 0 z) - jetEnergy d t a L :=
    funext (h.origin.observed_eq _ _ _)
  have ht : MemLp (fun z => (W/N)⁻¹*tangentEntry d t a P a 0 z) 2 μ :=
    (h.tangent_mem hp 0).const_mul _
  rw [measuredShift,shift,drift_eq,velocity,he,cov_swap μ _ (_-_),
    cov_diff ht (h.jet_mem L) (h.origin.ordinary_mem 0),cov_scale_left,
    cov_swap μ (jetEnergy _ _ _ _),cov_swap μ (tangentEntry _ _ _ _ _ _)]
  field_simp
  ring

end SegmentSafe

theorem Finish.segment_close (h : Finish μ d t a L P W N D A H) (g : SegmentSafe d t a m M)
    (hw : 0 < W) (hp : Mark P) :
    Close (reading μ N t d a) (measuredShift μ N t a d P a) a L
      (primary μ d t a) (velocity μ d t a L P (W/N)) W N D A H := by
  refine ⟨h.measured,h.model,?_,?_,?_,?_,h.capacity,h.direction⟩
  · have hh := h.mean 0 0
    simp only [reading,raw,primary,g.origin.ordinary_cov,sub_self,abs_zero]
    linarith only [hh,abs_nonneg (cosine (Meter.mean μ (ordinary d t a)) 0 0)]
  · rw [reading,raw,add_sub_cancel_left]
    exact ten_bound _ h.mean
  · rw [g.velocity_diff hw L hp,abs_mul,abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left h.connected hw.le).trans_eq (by ring)
  · have he := ten_bound _ h.marked
    rw [ten_add,cancels,← sub_eq_add_neg] at he
    exact he

namespace Finish
variable (h : Finish μ d t a L P W N D ε H)
include h

theorem segment_projected (g : SegmentSafe d t a m M) (p : Mark P) (hn : 0 < N) (hw : 0 < W)
    (hH : H+ε ≤ R*N^ξ) :
    |2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0)| ≤ baseCost R N ξ W/N := by
  have he := (h.segment_close g hw p).drift
  change |N*Moment.drift μ (ordinary d t a 0) (tangentEntry d t a P a 0) -
    W*velocity μ d t a L P (W/N)| ≤ _ at he
  rw [drift_eq] at he
  have hh : |velocity μ d t a L P (W/N)| ≤ H/N := by
    have hh := h.capacity
    rw [abs_mul,abs_of_pos hn,mul_comm] at hh
    exact (le_div_iff₀ hn).mpr hh
  have hd := mul_le_mul_of_nonneg_left hh hw.le
  have hu : |W*velocity μ d t a L P (W/N)| ≤ W*(H/N) := by
    rw [abs_mul,abs_of_pos hw]
    exact hd
  rw [le_div_iff₀ hn,mul_comm]
  rw [show N*|2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0)| =
      |N*(2*cov μ (ordinary d t a 0) (tangentEntry d t a P a 0))| by
    rw [abs_mul N,abs_of_pos hn]]
  have hg (x y : ℝ) : |x| ≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add_le (x-y) y
  refine (hg _ (W*velocity μ d t a L P (W/N))).trans ?_
  unfold baseCost
  have hb := mul_le_mul_of_nonneg_right hH (div_pos hw hn).le
  exact (add_le_add he hu).trans ((le_of_eq (by ring)).trans hb)

end Finish
end Critical.LinearFlow.Meter
