import Critical.TransitArcPinNull

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinBalancedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {G : Ω → Op} {X Y : Ω → ℝ}

def CenteredTest (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Integrable X μ ∧ (∫ z, X z ∂μ) = 0

theorem CenteredTest.scale (h : CenteredTest μ X) (p : ℝ) :
    CenteredTest μ (fun z => p*X z) :=
  ⟨h.1.const_mul p,by rw [integral_const_mul,h.2,mul_zero]⟩

theorem CenteredTest.diff (h : CenteredTest μ X) (g : CenteredTest μ Y) :
    CenteredTest μ (fun z => X z-Y z) :=
  ⟨h.1.sub g.1,by rw [integral_sub h.1 g.1,h.2,g.2,sub_zero]⟩

theorem CenteredTest.replace (h : CenteredTest μ X) (he : X =ᵐ[μ] Y) :
    CenteredTest μ Y :=
  ⟨h.1.congr he,(integral_congr_ae he.symm).trans h.2⟩

def pinPair (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (s : ℝ) (G : Ω → Op) (k : I) (z : Ω) :=
  let R := reaction d t (line a s) z
  let T := connector t a s
  entry (mode k) (G z*T*R+R*T*G z)

theorem pin_pair_identity (g : Safe d t a M) (hs : s ∈ Icc (0:ℝ) 1) (k : I)
    (hg : Symmetric (G z)) :
    pinColumn d t a s G z k =
      (refSum t (line a s) k)^2*pinPair d t a s G k z -
      2*refSum t (line a s) k*refVelocity t a s k*entry (mode k) (G z) := by
  have ht := g.origin.positive
  have ha := g.origin.small
  have hc := connector_symmetric ht ha hs
  have hh := crossed_eq (p:=refSum t (line a s) k) ((g _ hs).symmetric z) hg hc
    (connector_mode ht ha hs k)
  rw [quadratic_swap hc,← two_mul] at hh
  unfold pinPair
  simp only [entry,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re] at hh ⊢
  exact hh

theorem pin_null (g : Safe d t a M) (hs : s ∈ Icc (0:ℝ) 1)
    (hg : ∀ᵐ z ∂μ, Symmetric (G z))
    (hl : ∀ k, CenteredTest μ (fun z => entry (mode k) (G z)))
    (hp : ∀ k, CenteredTest μ (pinPair d t a s G k)) :
    PinNull μ d t a s G := by
  constructor
  · intro k
    exact (hl k).scale ((refSum t (line a s) k)^2)
  intro k
  refine (((hp k).scale ((refSum t (line a s) k)^2)).diff ((hl k).scale
    (2*refSum t (line a s) k*refVelocity t a s k))).replace ?_
  exact hg.mono fun z hz => (pin_pair_identity g hs k hz).symm

end Critical.LinearFlow.Meter
