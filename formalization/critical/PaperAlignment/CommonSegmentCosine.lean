import PaperAlignment.CommonSegmentBand
import Critical.FastColumnCumulants

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentCosineSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentCosineOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R : ℝ}

namespace SegmentSafe
variable (h : SegmentSafe d t a m M)
include h

theorem energy_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hs : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    HasSum (fun k => segmentVelocity t a m s k*shell μ (vector d t (segmentAt a m s))
      (vector d t (segmentAt a m s)) i j k) (cosine (mean μ (segmentEnergy d t a m s)) i j) :=
  cosine_series μ (h _ hs).column (h _ hs).column
    (segment_velocity_sum h.origin.positive h.origin.small h.endPoint.small hs) i j

theorem energy_mark_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hp : Mark P)
    (hs : s ∈ Icc (0:ℝ) 1) (i j : Fin 4) :
    HasSum (fun k => 2 * (segmentVelocity t a m s k * shell μ (markedVector d t a P (segmentAt a m s))
      (vector d t (segmentAt a m s)) i j k)) (cosine (mean μ (segmentMarkedEnergy d t a m P s)) i j) := by
  let v (k : I) := FiniteColumn.freeze (h.markedMom hp k) hs
  have he := (cosine_series μ v (h _ hs).column
    (segment_velocity_sum h.origin.positive h.origin.small h.endPoint.small hs) i j).mul_left 2
  let r := segmentConnector t a m s
  let Q := fun k z => quadratic r (markedVector d t a P (segmentAt a m s) k z) (vector d t (segmentAt a m s) k z)
  have he' : mean μ (segmentMarkedEnergy d t a m P s) = fun k => 2 * mean μ Q k := by
    funext k
    unfold mean segmentMarkedEnergy
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [two_mul,quadratic_swap (segment_connector_symmetric h.origin.positive h.origin.small h.endPoint.small hs)
      (vector d t (segmentAt a m s) k z)]
  rw [he',cosine_multiple]
  exact he

theorem kinetic_charge (hu : t ≤ 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : Oscillation i j (shell μ (vector d t (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t A B)
    (hh : ∀ k, Switched i j k → t*|mean μ (ordinary d t (segmentAt a m s)) k| ≤ R) :
    |cosine (mean μ (remainder (a-m) (segmentFree t a m) (fun u => ordinary d t (segmentAt a m u))
      (segmentEnergy d t a m) s)) i j| ≤ ‖a-m‖*(1024*R+shellPrice A B) :=
  segment_projected_charge h.origin.positive h.origin.small h.endPoint.small hs
    (fun k => (h.ordinaryMom k).int hs) (fun k => (h.energyMom k).int hs) hh
    (hc.segment_charge h.origin.positive hu h.origin.small h.endPoint.small hs hA hB (h.energy_sum μ hs i j))

theorem mixed_charge (hp : Mark P) (hu : t ≤ 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : Oscillation i j
      (shell μ (markedVector d t a P (segmentAt a m s)) (vector d t (segmentAt a m s)) i j) t A B)
    (hh : ∀ k, Switched i j k → t*|mean μ (tangentEntry d t a P (segmentAt a m s)) k| ≤ R) :
    |cosine (mean μ (remainder (a-m) (segmentFree t a m) (fun u => tangentEntry d t a P (segmentAt a m u))
      (segmentMarkedEnergy d t a m P) s)) i j| ≤ ‖a-m‖*(1024*R+2*shellPrice A B) := by
  refine segment_projected_charge h.origin.positive h.origin.small h.endPoint.small hs
    (fun k => (h.tangentMom hp k).int hs) (fun k => (h.markedEnergyMom hp k).int hs) hh ?_
  refine finite_test (h.energy_mark_sum μ hp hs i j) fun J => ?_
  rw [← Finset.mul_sum,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_left_comm ‖a-m‖]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (hc.segment_sum h.origin.positive hu h.origin.small h.endPoint.small hs hA hB J)) zero_le_two

end SegmentSafe
end Critical.LinearFlow.Meter
