import Critical.TransitArcPinOwn

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinNullSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

variable {G : Ω → Op}

structure PinNull (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (s : ℝ) (G : Ω → Op) : Prop where
  low : ∀ k, Integrable (pinEntry t a s G k) μ ∧ (∫ z, pinEntry t a s G k z ∂μ) = 0
  mixed : ∀ k, Integrable (fun z => pinColumn d t a s G z k) μ ∧
    (∫ z, pinColumn d t a s G z k ∂μ) = 0

def pinChange (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (P : Ω → Op) (s : ℝ) (G : Ω → Op) :=
  fun z => moved d t a P (line a s) z + G z

theorem pinChange_low (k : I) (z : Ω) :
    pinEntry t a s (pinChange d t a P s G) k z =
      tangentEntry d t a P (line a s) k z + pinEntry t a s G k z := by
  simp only [pinEntry,pinLow,pinChange,tangentEntry,differential,entry,
    ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,mul_add]

theorem pinChange_mixed (g : Safe d t a M) (hs : s ∈ Icc (0:ℝ) 1) (k : I) (z : Ω) :
    pinColumn d t a s (pinChange d t a P s G) z k =
      markedEnergy d t a P s k z + pinColumn d t a s G z k := by
  rw [← pinMixed_eq g hs P k z]
  simp only [pinColumn,pinMixed,pinChange,quadratic,marked,
    ContinuousLinearMap.add_apply,smul_add,map_add,inner_add_right,Complex.add_re,mul_add]

variable [IsProbabilityMeasure μ]

def PinTests.corrected (g : Safe d t a M) (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1)
    (hg : PinNull μ d t a s G) (hi : Integrable D μ) (hh : (∫ z, D z ∂μ) ≤ B)
    (hw : ∀ᵐ z ∂μ, PinMeasured t a s i j (pinChange d t a P s G z) (D z)) :
    PinTests μ d t a P s i j B where
  Q := pinChange d t a P s G
  D := D
  integrable := hi
  paid := hh
  wave := hw
  low k _ := by
    simp only [pinChange_low]
    rw [integral_add ((g.tangentMom hp k).int hs) (hg.low k).1,(hg.low k).2,add_zero]
    rfl
  mixed := by
    let F (k : I) (z : Ω) := pinColumn d t a s (pinChange d t a P s G) z k
    have hf (k : I) : Integrable (F k) μ := by
      simp only [F,pinChange_mixed g hs]
      exact ((g.markedEnergyMom hp k).int hs).add (hg.mixed k).1
    have he : mean μ F = mean μ (markedEnergy d t a P s) := by
      funext k
      simp only [mean,F,pinChange_mixed g hs]
      rw [integral_add ((g.markedEnergyMom hp k).int hs) (hg.mixed k).1,(hg.mixed k).2,add_zero]
    rw [← he]
    exact pin_expectation hf i j

end Critical.LinearFlow.Meter
