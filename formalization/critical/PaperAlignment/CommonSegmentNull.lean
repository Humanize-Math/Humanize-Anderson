import PaperAlignment.CommonSegmentTests
import Critical.TransitArcPinCombined
import Critical.TransitArcShapeAllowance

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentNullSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass
variable {G : Ω → Op}

structure SegmentPinNull (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (s : ℝ) (G : Ω → Op) : Prop where
  low : ∀ k, Integrable (segmentPinEntry t a m s G k) μ ∧ (∫ z, segmentPinEntry t a m s G k z ∂μ) = 0
  mixed : ∀ k, Integrable (fun z => segmentPinColumn d t a m s G z k) μ ∧
    (∫ z, segmentPinColumn d t a m s G z k ∂μ) = 0

def segmentPinChange (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (P : Ω → Op) (s : ℝ) (G : Ω → Op) :=
  fun z => moved d t a P (segmentAt a m s) z + G z

theorem segmentPinChange_low (k : I) (z : Ω) :
    segmentPinEntry t a m s (segmentPinChange d t a m P s G) k z =
      tangentEntry d t a P (segmentAt a m s) k z + segmentPinEntry t a m s G k z := by
  simp only [segmentPinEntry,pinLow,segmentPinChange,tangentEntry,differential,entry,
    ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,mul_add]

theorem segmentPinChange_mixed (g : SegmentSafe d t a m M) (hs : s ∈ Icc (0:ℝ) 1) (k : I) (z : Ω) :
    segmentPinColumn d t a m s (segmentPinChange d t a m P s G) z k =
      segmentMarkedEnergy d t a m P s k z + segmentPinColumn d t a m s G z k := by
  rw [← segmentPinMixed_eq g hs P k z]
  simp only [segmentPinColumn,segmentPinMixed,segmentPinChange,quadratic,marked,
    ContinuousLinearMap.add_apply,smul_add,map_add,inner_add_right,Complex.add_re,mul_add]

variable [IsProbabilityMeasure μ]

def SegmentPinTests.corrected (g : SegmentSafe d t a m M) (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1)
    (hg : SegmentPinNull μ d t a m s G) (hi : Integrable D μ) (hh : (∫ z, D z ∂μ) ≤ B)
    (hw : ∀ᵐ z ∂μ, SegmentPinMeasured t a m s i j (segmentPinChange d t a m P s G z) (D z)) :
    SegmentPinTests μ d t a m P s i j B where
  Q := segmentPinChange d t a m P s G
  D := D
  integrable := hi
  paid := hh
  wave := hw
  low k _ := by
    simp only [segmentPinChange_low]
    rw [integral_add ((g.tangentMom hp k).int hs) (hg.low k).1,(hg.low k).2,add_zero]
    rfl
  mixed := by
    let F (k : I) (z : Ω) := segmentPinColumn d t a m s (segmentPinChange d t a m P s G) z k
    have hf (k : I) : Integrable (F k) μ := by
      simp only [F,segmentPinChange_mixed g hs]
      exact ((g.markedEnergyMom hp k).int hs).add (hg.mixed k).1
    have he : mean μ F = mean μ (segmentMarkedEnergy d t a m P s) := by
      funext k
      simp only [mean,F,segmentPinChange_mixed g hs]
      rw [integral_add ((g.markedEnergyMom hp k).int hs) (hg.mixed k).1,(hg.mixed k).2,add_zero]
    rw [← he]
    exact pin_expectation hf i j

def segmentPinDrift (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a m : Coordinates.Kinetic)
    (s : ℝ) (G : Ω → Op) :=
  cov μ (ordinary d t (segmentAt a m s) 0) (fun z => segmentPinColumn d t a m s G z 0) +
  cov μ (segmentEnergy d t a m s 0) (segmentPinEntry t a m s G 0)

theorem SegmentPinNull.drift (h : SegmentPinNull μ d t a m s G)
    (g : SegmentSafe d t a m M) (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1)
    (hc : segmentPinDrift μ d t a m s G = 0) :
    2*cov μ (segmentMarkedEnergy d t a m P s 0) (ordinary d t (segmentAt a m s) 0) +
      2*cov μ (segmentEnergy d t a m s 0) (tangentEntry d t a P (segmentAt a m s) 0) =
      2*segmentPinDrift μ d t a m s (segmentPinChange d t a m P s G) := by
  have hch : segmentPinEntry t a m s (segmentPinChange d t a m P s G) 0 =
      fun z => tangentEntry d t a P (segmentAt a m s) 0 z + segmentPinEntry t a m s G 0 z :=
    funext fun _ => segmentPinChange_low _ _
  simp only [segmentPinDrift,hch,segmentPinChange_mixed g hs] at hc ⊢
  rw [pin_cov_add (g.ordinaryMom 0) hs ((g.markedEnergyMom hp 0).int hs) (h.mixed 0).1,
    pin_cov_add (g.energyMom 0) hs ((g.tangentMom hp 0).int hs) (h.low 0).1,
    cov_swap μ (segmentMarkedEnergy d t a m P s 0)]
  linarith only [hc]

end Critical.LinearFlow.Meter
