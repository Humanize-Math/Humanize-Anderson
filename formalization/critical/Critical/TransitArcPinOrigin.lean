import Critical.TransitArcPinBalanced

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinZeroWaveSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

theorem pin_velocity_zero (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ) :
    refVelocity t a s 0 = 0 := by
  simp [refVelocity,corrSlope,symbol_zero]

theorem pin_energy_zero (g : Safe d t a M) (hs : s ∈ Icc (0:ℝ) 1) (z : Ω) :
    let R := reaction d t (line a s) z
    let T := connector t a s
    energy d t a s 0 z = (refSum t (line a s) 0)^2*entry (mode 0) (R*T*R) := by
  have ht := g.origin.positive
  have ha := g.origin.small
  have hh := quadratic_eq (p:=refSum t (line a s) 0) ((g _ hs).symmetric z)
    (connector_symmetric ht ha hs) (connector_mode ht ha hs 0)
    ((torusOperatorMode_orthonormal 1).norm_eq_one 0)
  rw [pin_velocity_zero,mul_zero,zero_mul,sub_zero,add_zero] at hh
  exact hh

theorem pin_column_zero (g : Safe d t a M) (hs : s ∈ Icc (0:ℝ) 1)
    (hg : Symmetric (G z)) :
    pinColumn d t a s G z 0 = (refSum t (line a s) 0)^2*pinPair d t a s G 0 z := by
  rw [pin_pair_identity g hs 0 hg,pin_velocity_zero,mul_zero,zero_mul,sub_zero]

open Shield.Alarm.Mass
theorem pin_cov_eq {X Y Z : Ω → ℝ} (h : X =ᵐ[μ] Y) : cov μ Z X = cov μ Z Y := by
  unfold cov
  rw [integral_congr_ae h]
  exact congrArg (fun x => x-_) (integral_congr_ae
    (show (fun z => Z z*X z) =ᵐ[μ] (fun z => Z z*Y z) from
      h.mono fun z hz => congrArg (Z z * ·) hz))

end Critical.LinearFlow.Meter
