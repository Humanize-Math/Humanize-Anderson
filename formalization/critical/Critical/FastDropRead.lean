import Critical.FastDrop

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastDropReadSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastDropReadOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

namespace Drop
variable {R S U : ℝ → Op} {p q : Op} {r : ℝ}

/-- The two vectors entering the derivative of the mask itself are held fixed. -/
def loss (e : E₀) (c : ℝ) (A B C : Op) :=
  -(c^2*quadratic C (B e) (A e))

def lossMark (e : E₀) (c : ℝ) (A B J p q : Op) (U : ℝ → Op) (r σ : ℝ) :=
  -(c^2*(quadratic (U r) (movingPulse B J q σ e) (A e) +
    quadratic (U r) (B e) (movingPulse A J p σ e) +
    σ⁻¹ * deriv (fun u => quadratic (U u) (B e) (A e)) r))

theorem unmarked {A B C : Op} (h : A-B = B*C*A) (hs : Symmetric B) (e : E₀) (c : ℝ) :
    diagonal e c B - diagonal e c A = loss e c A B C := by
  have he : entry e A - entry e B = quadratic C (B e) (A e) := by
    rw [show entry e A - entry e B = entry e (A-B) by
      rw [entry,entry,entry,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re],
      h,entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,quadratic,hs]
  rw [loss,← he,diagonal,diagonal]
  ring

theorem marked (h : ∀ᶠ u in 𝓝 r, R u-S u = S u*U u*R u)
    (hu : ContinuousAt U r) (hp : HasDerivAt R p r) (hq : HasDerivAt S q r)
    {J : Op} (hs : Symmetric (S r)) (hj : Symmetric J) (ht : Symmetric q)
    (e : E₀) (c σ : ℝ) :
    differential e c (movingPulse (S r) J q σ) - differential e c (movingPulse (R r) J p σ) =
      lossMark e c (R r) (S r) J p q U r σ := by
  let T := p-q-q*U r*R r-S r*U r*p
  have hy : HasDerivAt (fun u => quadratic (U u) (S r e) (R r e)) (entry e T) r := by
    apply (entry_deriv e (frozen h hu hp hq)).congr_of_eventuallyEq
    filter_upwards with u
    rw [entry,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,quadratic,hs]
  have hz : entry e (movingPulse (R r) J p σ) - entry e (movingPulse (S r) J q σ) =
      quadratic (U r) (movingPulse (S r) J q σ e) (R r e) +
      quadratic (U r) (S r e) (movingPulse (R r) J p σ e) + σ⁻¹ * entry e T := by
    rw [show ∀ A B, entry e A - entry e B = entry e (A-B) by
      intro A B; rw [entry,entry,entry,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re],
      frozen_move h.self_of_nhds]
    simp only [entry,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply,inner_add_right,Complex.add_re,quadratic]
    rw [hs,pulse_symm hs hj ht σ,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul]
  rw [lossMark,hy.deriv,← hz,differential,differential]
  ring

end Drop
end Critical.LinearFlow.Meter

