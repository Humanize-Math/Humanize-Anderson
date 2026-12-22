import Critical.TransitArcSpreadFourth

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadDualSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

theorem FourthLeg.pair_diff (hf : FourthLeg ν F₁ A) (hg : FourthLeg ν G₁ B)
    (h₁ : FourthLeg ν (F-F₁) (A*C)) (h₂ : FourthLeg ν (G₁-G₂) (B*C)) (p : ℝ) :
    SpreadAt μ₀ (weightedInner p F G₁ - weightedInner p F₁ G₂) (2*|p| *A*B*C) := by
  have he : weightedInner p F G₁ - weightedInner p F₁ G₂ =
      weightedInner p (F-F₁) G₁ + weightedInner p F₁ (G₁-G₂) := by
    funext z
    simp only [weightedInner,Pi.sub_apply,Pi.add_apply,inner_sub_left,inner_sub_right,
      Complex.sub_re]
    ring
  rw [he]
  exact ((h₁.pair hg p).add (hf.pair h₂ p)).increase (le_of_eq (by ring))

def pairedReading (p : ℝ) (q : E₀ × E₀) := p*(⟪q.1,q.2⟫_ℂ).re

omit [IsProbabilityMeasure μ] in
theorem paired_reading_indep (p : ℝ)
    (h : IndepFun (fun z => (F z,G₁ z)) (fun z => (F₁ z,G₂ z)) μ) :
    IndepFun (weightedInner p F G₁) (weightedInner p F₁ G₂) μ := by
  have hm : Measurable (pairedReading p) := by
    unfold pairedReading
    exact (continuous_const.mul (Complex.continuous_re.comp
      (continuous_fst.inner continuous_snd))).measurable
  exact h.comp hm hm

structure PairedNear (ν : ProbabilityMeasure Ω) (F G : Ω → E₀)
    (A B ε : ℝ) (U V : Ω → E₀) : Prop where
  left : FourthLeg ν U A
  right : FourthLeg ν V B
  first : FourthLeg ν (F-U) (A*ε)
  second : FourthLeg ν (G-V) (B*ε)

end Critical.LinearFlow.Meter
