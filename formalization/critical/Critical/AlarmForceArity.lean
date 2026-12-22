import Critical.AlarmForceArms

/-! A projected hierarchy of connected kernels. Each envelope has
its own scale and each covariance has just one ideal heat pairing. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open MeasureTheory PAM4D FixedMass
open scoped FixedMass ComplexConjugate InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {Z : Type} [MeasurableSpace Z]
structure Arity (μ : Measure Z) (V : Z → UnitTorusOperator) (x b R M E T F κ : ℝ) : Prop where
  meanEntry : ∀ p r, ‖∫ z, entry V x p r z ∂μ‖ ≤ R * (arm κ (Real.exp x) p r / (Real.exp x)^6)
  meanRow : ∀ r, ‖∫ z, row V x r z ∂μ‖ ≤ R/(Real.exp x)^2
  meanCol : ∀ s, ‖∫ z, col V x s z ∂μ‖ ≤ R/(Real.exp x)^2
  edgeMark : ∀ p r, Approx (uvOrderedCumulant μ ![entry V x p r,mark μ V])
    (ideal x b p r) M E (arm κ (Real.exp x) p r / (Real.exp x)^4)
  edgeProbe : ∀ p q r, Approx (uvOrderedCumulant μ ![entry V x p r,conj ∘ probe μ V x q])
    (joint x b p q r) M E (fork κ (Real.exp x) p q r / (Real.exp x)^8)
  colMark : ∀ s, Approx (uvOrderedCumulant μ ![col V x s,mark μ V]) b M E 1
  colProbe : ∀ p s, Approx (uvOrderedCumulant μ ![col V x s,probe μ V x p])
    (ideal x b s p) M E (arm κ (Real.exp x) s p / (Real.exp x)^4)
  colConj : ∀ q s, Approx (uvOrderedCumulant μ ![col V x s,conj ∘ probe μ V x q])
    (ideal x b s q) M E (arm κ (Real.exp x) s q / (Real.exp x)^4)
  rowProbe : ∀ p r, Approx (uvOrderedCumulant μ ![row V x r,probe μ V x p])
    (ideal x b p r) M E (arm κ (Real.exp x) p r / (Real.exp x)^4)
  rowConj : ∀ q r, Approx (uvOrderedCumulant μ ![row V x r,conj ∘ probe μ V x q])
    (ideal x b q r) M E (arm κ (Real.exp x) q r / (Real.exp x)^4)
  edgeCol : ∀ p q r s,
    ‖uvOrderedCumulant μ ![entry V x p r,col V x s,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q r / (Real.exp x)^10)
  edgeMarked : ∀ p q r,
    ‖uvOrderedCumulant μ ![entry V x p r,mark μ V,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q r / (Real.exp x)^6)
  colMarked : ∀ q s,
    ‖uvOrderedCumulant μ ![col V x s,mark μ V,conj ∘ probe μ V x q]‖ ≤
      T * (arm κ (Real.exp x) s q / (Real.exp x)^2)
  colBoth : ∀ p q s,
    ‖uvOrderedCumulant μ ![col V x s,probe μ V x p,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q s / (Real.exp x)^6)
  rowBoth : ∀ p q r,
    ‖uvOrderedCumulant μ ![row V x r,probe μ V x p,conj ∘ probe μ V x q]‖ ≤
      T * (fork κ (Real.exp x) p q r / (Real.exp x)^6)
  edgeFour : ∀ p q r s,
    ‖uvOrderedCumulant μ ![entry V x p r,col V x s,mark μ V,conj ∘ probe μ V x q]‖ ≤
      F * (fork κ (Real.exp x) p q r / (Real.exp x)^8)
  centerFour : ∀ p q r s,
    ‖uvOrderedCumulant μ ![row V x r,col V x s,probe μ V x p,conj ∘ probe μ V x q]‖ ≤
      F * (fork κ (Real.exp x) p q r / (Real.exp x)^8)

structure Sizes (R M E T F A B : ℝ) : Prop where
  mean : 0 ≤ R
  pair : 0 ≤ M
  defect : 0 ≤ E
  cubic : 0 ≤ T
  quartic : 0 ≤ F
  third : T ≤ A
  one_two : R*M ≤ A
  fourth : F ≤ B
  one_three : R*T ≤ B
  two_two : 2*M*E ≤ B

end Critical.Shield.Alarm.Mass.Force
