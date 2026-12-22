import Critical.Resolver
import Critical.RandomKinetic

/-! A fixed elliptic principal operator on the Fourier domain. The
bounded part need only be measurable on each vector. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

structure Kinetic where
  D : Hamiltonian
  G : Operator
  inv : IsDomainInverse D G
  compact : IsCompactOperator G
  lower : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)‖^2 ≤
    2*(⟪D u,(u:UnitTorusL2)⟫_ℂ).re
  near : ∀ u : UnitTorusDomain, ‖D u - torusFreeGenerator 1 u‖ ≤ ‖torusFreeGenerator 1 u‖/2
  symm : ∀ x y : UnitTorusDomain, ⟪D x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),D y⟫_ℂ

structure Sample (Z : Type*) [MeasurableSpace Z] where
  ref : Kinetic
  V : Z → Operator
  meas : ∀ u, Measurable (fun z => V z u)
  symm : ∀ z (x y : UnitTorusL2), ⟪V z x,y⟫_ℂ = ⟪x,V z y⟫_ℂ

namespace Sample
variable {Z : Type*} [MeasurableSpace Z] (d : Sample Z)

def A (z : Z) : Hamiltonian :=
  d.ref.D + (d.V z).toLinearMap.comp UnitTorusDomain.subtype

theorem apply (z : Z) (u : UnitTorusDomain) :
    d.A z u = d.ref.D u + d.V z (u:UnitTorusL2) := rfl

theorem symmetric (z : Z) (x y : UnitTorusDomain) :
    ⟪d.A z x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),d.A z y⟫_ℂ := by
  rw [apply,apply,inner_add_left,inner_add_right,d.ref.symm,d.symm]

end Sample
end Critical.Modes
