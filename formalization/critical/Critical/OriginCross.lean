import Critical.OriginPotential

/-! Resolve the first wave correction once more to expose the
quadratic Wick product. The subsequent insertion cost and the
nonlinear response remain separate. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "State" => Trajectory.Body
local notation "I" => Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ) (z : Z)
local notation "e" => torusOperatorMode 1

def mixedAt (U D : UnitTorusOperator) (k : I) :=
  potentialCross D (a.a.shortGreen a.s (U (e k))) k

def recovered (U : UnitTorusOperator) (k : I) :=
  a.a.shortGreen a.s ((a.field z + U) (e k))

def remainderAt (v : State) (p : ℝ) (U D J : UnitTorusOperator) (k : I) :=
  2*diagonalPart v p k*(shortAt a k * obs k (a.field z)) -
  obs k J - potentialCross J (correctionAt a z k : UnitTorusL2) k -
  potentialCross D (recovered a z U k) k +
  testingAt v ((p:ℂ) • 1 + (D+J)) (correctionAt a z k)

theorem cross_split (U D J : UnitTorusOperator) (k : I) :
    potentialCross (D+J) (correctionAt a z k : UnitTorusL2) k =
      potentialCross J (correctionAt a z k : UnitTorusL2) k +
      potentialCross D (recovered a z U k) k - mixedAt a U D k := by
  simp only [potentialCross,recovered,mixedAt,correctionAt,
    ContinuousLinearMap.add_apply,map_add,inner_add_left,inner_add_right,Complex.add_re]
  ring

theorem response_cross (v : State) (p : ℝ) (U D J : UnitTorusOperator) (k : I) :
    (a.base^2/(shortAt a k)^2)*obs k (sandwich a z v ((p:ℂ) • 1 + (D+J))) =
      diagonalPart v p k - obs k D + mixedAt a U D k + remainderAt a z v p U D J k := by
  rw [response_expand,cross_split a z U,map_add,remainderAt]
  ring

theorem recovered_eq {U L : UnitTorusOperator} (h : a.b.V z = (L+U)) (k : I) :
    recovered a z U k =
      a.a.shortGreen a.s ((-L + a.b.V z*a.G z*a.b.V z) (e k)) := by
  rw [recovered,Contact.field,show -(a.b.V z)+a.b.V z*a.G z*a.b.V z+U =
    -L + a.b.V z*a.G z*a.b.V z by rw [h];abel]

theorem mixed_operator (U D : UnitTorusOperator)
    (hu : ∀ f g : UnitTorusL2, ⟪U f,g⟫_ℂ = ⟪f,U g⟫_ℂ) (k : I) :
    mixedAt a U D k =
      obs k (U * a.a.shortGreen a.s * D + D * a.a.shortGreen a.s * U) := by
  rw [mixedAt,potentialCross,obs_real,ContinuousLinearMap.add_apply,inner_add_left,
    Complex.add_re,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hu,a.a.sym_short]

end Critical.Shield.Method.Vary.Gauge.Shot
