import Critical.TransitArcPinRest
import Critical.FastWaveFinish

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentFinalBoxSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance commonSegmentFinalBoxOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

open TwoLoop.Return.Difference

variable {β ξ : ℝ}

theorem Secure.segment_finish (h : Secure d t a M) (hb : 0 < β) (hn : 0 < N)
    (hu : t ≤ 1) (hl : ‖L‖ ≤ 1) (hb₀ : ‖L‖ ≤ H)
    (he : Real.sqrt (N^ξ)/N ≤ A/N/(2*endSpread β N))
    (hx : N*primary μ d t a ≤ 256/β)
    (hmodel : N*primary μ d t a ∈ Icc (1/D) D)
    (hnear : ‖a‖+A ≤ radius) (hA : 0 ≤ A)
    (hcap : |N*velocity μ d t a L P (W/N)| ≤ H)
    (ho : ∀ i j, |cosine (Meter.mean μ (ordinary d t a)) i j| ≤ A/2)
    (hm : ∀ i j, |cosine (Meter.mean μ (tangentEntry d t a P a) +
       metricSymbol ((W/N) • L)) i j| ≤ A*(W/N)/2)
    (hlegs : EndLegs (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω) d t a L N (Real.sqrt (N^ξ))) :
    Finish μ d t a L P W N D A H := by
  have hf := hlegs.spread h.positive hu h.small hl hn (Real.sqrt_nonneg _)
  refine ⟨?_,⟨hmodel,?_⟩,ho,h.final_cov hb hn hx (hf.increase he),hm,hcap,hb₀⟩
  · rw [reading,raw,h.ordinary_cov]
    refine ⟨hmodel,Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    exact (norm_add_le a _).trans ((add_le_add le_rfl (ten_bound _ ho)).trans hnear)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_add_of_nonneg_right hA).trans hnear

#print axioms Secure.segment_finish
end Critical.LinearFlow.Meter
