import PaperAlignment.CommonSegmentCumulants
import Critical.TransitArcPinCombined
import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentShapeSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem segment_connector_smooth (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SmoothAt (Trajectory.FirstContact.Outer.Modulation.shift k) (segmentConnector t a m s) (Real.sqrt t) (14000000*‖a-m‖/t) := by
  simpa only [norm_neg] using screenJet_smooth ht (segment_norm ha hm hs) (-(a-m)) hk

variable [IsProbabilityMeasure μ]

theorem SegmentSafe.shape_mean (h : SegmentSafe d t a m M) (hu : t ≤ 1) (hs : s ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (hk : 0 < κ)
    (hh : ∀ z, Rapid (reaction d t (segmentAt a m s) z) (Real.sqrt t) C κ) (i j : Fin 4) :
    |cosine (mean μ (segmentEnergy d t a m s)) i j| ≤ ‖a-m‖*shapePrice (C*Real.exp (8*κ)*shellFactor κ) := by
  have ht := h.origin.positive
  have ha := h.origin.small
  have hm := h.endPoint.small
  have hw := Real.sqrt_pos.mpr ht
  have he := direction_bound i j
  refine shape_average (fun k => (h.energyMom k).int hs) ?_
  intro z
  have hr := rapid_modulation _ (fun {_ _} hf => hh z hf) hc hw (Real.sqrt_le_one.mpr hu) hk he
  rw [Real.sq_sqrt ht.le] at hr
  have hv : 0 ≤ C*Real.exp (8*κ)*shellFactor κ :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hr.zero) ht
  exact shape_energy hr ((h _ hs).symmetric z) ht hu (segment_norm ha hm hs) hv
    (segment_connector_smooth ht ha hm hs he)

end Critical.LinearFlow.Meter
