import PaperAlignment.CommonSegmentShape
import Critical.TransitArcPinCombined
import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentWaveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

def segmentPinMixed (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) (R Q : Op) (k : I) :=
  2*quadratic (segmentConnector t a m s)
    (displacement (mode k) (refSum t (segmentAt a m s) k) R)
    (marked (mode k) (refSum t (segmentAt a m s) k) Q)

theorem segmentPinMixed_eq (h : SegmentSafe d t a m M) (hs : s ∈ Icc (0:ℝ) 1) (P : Ω → Op) (k : I) (z : Ω) :
    segmentPinMixed t a m s (reaction d t (segmentAt a m s) z) (moved d t a P (segmentAt a m s) z) k =
      segmentMarkedEnergy d t a m P s k z := by
  rw [segmentMarkedEnergy,quadratic_swap (segment_connector_symmetric h.origin.positive h.origin.small h.endPoint.small hs),
    segmentPinMixed,two_mul]
  rfl

/-- The diagonal is tested directly. For the other reading the left part of
the connector may be kept on the tangent, so high modes can be damped. -/
structure SegmentPinMeasured (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ)
    (i j : Fin 4) (Q : Op) (A : ℝ) : Prop where
  diagonal : ∀ k, Switched i j k → |entry (mode k) Q| ≤ t*A
  column : ∃ T V : Op, segmentConnector t a m s*Q = T*V ∧
    SmoothAt (modShift (direction i j)) T (Real.sqrt t) (14000000*‖a-m‖/t) ∧ PinWave t i j V A

theorem PinWave.segment_measured (h : PinWave t i j U A) (ht : 0 < t)
    (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) : SegmentPinMeasured t a m s i j U A := by
  refine ⟨?_,segmentConnector t a m s,U,rfl,segment_connector_smooth ht ha hm hs (direction_bound i j),h⟩
  intro k hk
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  exact h.near k hk

theorem SegmentPinMeasured.low (h : SegmentPinMeasured t a m s i j U A) (ht : 0 < t) (hu : t ≤ 1)
    (hx : ‖x‖ ≤ 1/8) (hk : Switched i j k) : t*|pinLow t x U k| ≤ 65536*A := by
  have he := h.diagonal k hk
  have ha := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans he) ht
  have hp := refSum_pos ht hx k
  rw [pinLow,differential,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _)) ht.le).trans ?_
  have hb := pow_le_pow_left₀ (mul_nonneg ht.le hp.le) (hk.price ht hu hx) 2
  linarith only [mul_le_mul_of_nonneg_right hb ha]

theorem SegmentPinMeasured.mixed (h : SegmentPinMeasured t a m s i j U A) (ht : 0 < t) (hu : t ≤ 1)
    (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (hR : Symmetric R)
    (hr : SmoothAt (modShift (direction i j)) R (Real.sqrt t) (C*t)) :
    |cosine (segmentPinMixed t a m s R U) i j| ≤ 2*(‖a-m‖*pinPrice C*A) := by
  obtain ⟨T,V,he,hT,hV⟩ := h.column
  have hc := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hr.zero) ht
  have hh := pin_column hr hR ht hu (segment_norm ha hm hs) hc hT hV.shift hV.near
  have he' : segmentPinMixed t a m s R U = fun k => 2 * quadratic T
      (displacement (mode k) (refSum t (segmentAt a m s) k) R)
      (marked (mode k) (refSum t (segmentAt a m s) k) V) := by
    funext k
    rw [segmentPinMixed,quadratic,quadratic,marked,marked,map_smul,map_smul,
      ← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply]
  rw [he',pin_scale,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hh zero_le_two

end Critical.LinearFlow.Meter
