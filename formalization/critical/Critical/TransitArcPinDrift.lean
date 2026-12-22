import Critical.TransitArcPinOrigin

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinInvariantSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable [IsProbabilityMeasure μ] {G : Ω → Op}
open Shield.Alarm.Mass

omit [IsProbabilityMeasure μ] in
theorem pin_cov_add {X : ℝ → Ω → ℝ} {Y Z : Ω → ℝ}
    (h : Moment 0 1 X) (hs : s ∈ Icc (0:ℝ) 1) (hy : Integrable Y μ) (hz : Integrable Z μ) :
    cov μ (X s) (fun z => Y z+Z z) = cov μ (X s) Y + cov μ (X s) Z := by
  have int {F : Ω → ℝ} (hf : Integrable F μ) :
      Integrable (fun z => X s z*F z) μ :=
    hf.bdd_mul (h.meas _ hs).aestronglyMeasurable
      ⟨h.bound,fun z => by rw [Real.norm_eq_abs]; exact h.size _ hs z⟩
  simp only [cov,mul_add]
  rw [integral_add (int hy) (int hz),integral_add hy hz]
  ring

def pinDrift (μ : Measure Ω) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (s : ℝ) (G : Ω → Op) :=
  cov μ (ordinary d t (line a s) 0) (fun z => pinColumn d t a s G z 0) +
  cov μ (energy d t a s 0) (pinEntry t a s G 0)

theorem PinNull.drift (h : PinNull μ d t a s G)
    (g : Safe d t a M) (hp : Mark P) (hs : s ∈ Icc (0:ℝ) 1)
    (hc : pinDrift μ d t a s G = 0) :
    2*cov μ (markedEnergy d t a P s 0) (ordinary d t (line a s) 0) +
      2*cov μ (energy d t a s 0) (tangentEntry d t a P (line a s) 0) =
      2*pinDrift μ d t a s (pinChange d t a P s G) := by
  have hch : pinEntry t a s (pinChange d t a P s G) 0 =
      fun z => tangentEntry d t a P (line a s) 0 z + pinEntry t a s G 0 z :=
    funext fun _ => pinChange_low _ _
  simp only [pinDrift,hch,pinChange_mixed g hs] at hc ⊢
  rw [pin_cov_add (g.ordinaryMom 0) hs ((g.markedEnergyMom hp 0).int hs) (h.mixed 0).1,
    pin_cov_add (g.energyMom 0) hs ((g.tangentMom hp 0).int hs) (h.low 0).1,
    cov_swap μ (markedEnergy d t a P s 0)]
  linarith only [hc]

end Critical.LinearFlow.Meter
