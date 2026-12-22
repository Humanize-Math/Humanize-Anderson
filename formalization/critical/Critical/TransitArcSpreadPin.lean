import Critical.TransitArcSpreadCells

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadPinSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


/-- Heat may be moved to each leg before taking local moments. -/
structure SplitScreen (V J T : Op) : Prop where
  symmetric : Symmetric V
  fixes : V e₀ = e₀
  pull : V*J*V = T

theorem SplitScreen.zero (h : SplitScreen U R T) (f : E₀) :
    ⟪e₀,f⟫_ℂ = ⟪e₀,U f⟫_ℂ := by
  rw [← h.symmetric e₀ f,h.fixes]

theorem SplitScreen.pair (h : SplitScreen U R T) (f g : E₀) :
    ⟪f,T g⟫_ℂ = ⟪U f,R (U g)⟫_ℂ := by
  rw [h.symmetric f _,← h.pull,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]

structure SplitMoments (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Seed.Cover w)
    (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic) (s : ℝ)
    (Q : Ω → Op) (U J : Op) (ρ σ : ℝ) : Prop where
  screen : SplitScreen U J (connector t a s)
  plain : SplitBound μ b (refSum t (line a s) 0) (fun _ => e₀)
    (fun z => U (vector d t (line a s) 0 z)) ρ
  balance : ∃ η : ℝ, 1 ≤ η ∧
    SplitBound μ b 1 (fun z => U (vector d t (line a s) 0 z))
      (fun z => J (U (vector d t (line a s) 0 z))) (‖a‖*(ρ/η)) ∧
    SplitBound μ b ((refSum t (line a s) 0)^2) (fun _ => e₀)
      (fun z => U (Q z e₀)) (σ*(η*ρ))
  cross : SplitBound μ b 2 (fun z => U (vector d t (line a s) 0 z))
    (fun z => J (U (Meter.marked e₀ (refSum t (line a s) 0) (Q z)))) (‖a‖*(σ*ρ))

theorem SplitMoments.variances (h : SplitMoments μ b d t a s G U R ρ σ)
    (hw : 0 < w) (hu : w ≤ 1) (hr : 0 ≤ ρ) (hs : 0 ≤ σ) :
    PinVariances μ d t a s G ρ σ := by
  obtain ⟨η,hη,hq,hm⟩ := h.balance
  have hp := zero_lt_one.trans_le hη
  refine ⟨h.plain.spread hw hu hr ?_,⟨η,hη,hq.spread hw hu (by positivity) ?_,
    hm.spread hw hu (by positivity) ?_⟩,h.cross.spread hw hu (by positivity) ?_⟩
  · intro z
    rw [← h.screen.zero]
    exact low_vector e₀ ((torusOperatorMode_orthonormal 1).norm_eq_one 0)
      (refSum t (line a s) 0) (reaction d t (line a s) z)
  · intro z
    rw [one_mul,← h.screen.pair]
    rfl
  · intro z
    rw [← h.screen.zero]
    rfl
  · intro z
    rw [← h.screen.pair]
    rfl

end Critical.LinearFlow.Meter
