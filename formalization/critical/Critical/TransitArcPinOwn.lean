import Critical.TransitArcPinTests

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinOwnSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem pin_expectation {F : I → Ω → ℝ} (hf : ∀ k, Integrable (F k) μ) (i j : Fin 4) :
    (∫ z, cosine (fun l => F l z) i j ∂μ) = cosine (mean μ F) i j := by
  let k := direction i j
  symm
  change ((∫ z, F 0 z ∂μ) - ((∫ z, F k z ∂μ)+(∫ z, F (-k) z ∂μ))/2)/unit =
    ∫ z, (F 0 z - (F k z+F (-k) z)/2)/unit ∂μ
  have hq : Integrable (fun z => (F k z + F (-k) z)/2) μ :=
    ((hf k).add (hf (-k))).div_const 2
  rw [integral_div,integral_sub (hf 0) hq,integral_div,integral_add (hf k) (hf (-k))]

variable [IsProbabilityMeasure μ]

def PinTests.physical (g : Safe d t a M) (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1)
    (hi : Integrable D μ) (hh : (∫ z, D z ∂μ) ≤ B)
    (hw : ∀ᵐ z ∂μ, PinWave t i j (moved d t a P (line a s) z) (D z)) :
    PinTests μ d t a P s i j B where
  Q := moved d t a P (line a s)
  D := D
  integrable := hi
  paid := hh
  wave := hw.mono fun _ hz => hz.measured g.origin.positive g.origin.small hs
  low _ _ := rfl
  mixed := by
    have he (z : Ω) : pinColumn d t a s (moved d t a P (line a s)) z =
        fun k => markedEnergy d t a P s k z := funext fun _ => pinMixed_eq g hs P _ z
    simp only [pinContrast,he]
    exact pin_expectation (fun k => (g.markedEnergyMom hp k).int hs) i j

end Critical.LinearFlow.Meter
