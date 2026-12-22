import Critical.ModeSequence

/-! A measurable positive compact inverse after a sample-dependent
real shift on the common physical domain. -/

noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

structure Resolver {Z : Type*} [MeasurableSpace Z] (A : Z → Hamiltonian) where
  shift : Z → ℝ
  ms : Measurable shift
  R : Z → Operator
  mr : Measurable R
  source : ∀ z, Source (R z)
  eqn : ∀ z, IsDomainInverse
    (A z + ((shift z:ℂ) • (1:Operator)).toLinearMap.comp UnitTorusDomain.subtype) (R z)

end Critical.Modes
