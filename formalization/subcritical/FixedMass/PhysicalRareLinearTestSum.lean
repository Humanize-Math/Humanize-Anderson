import FixedMass.PhysicalNonlinearIntegrability
import FixedMass.PhysicalCoarseGaussianBranch
import FixedMass.RareGaussianLinear

/-! A rational combination used in the rare extraction is one test
of one field. This identity holds on the original noisy sample. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalRareLinearTestSumUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem microscopicGaussianPairing_finset_sum {Ω I : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε g : ℝ) (s : Finset I)
    (c : I → ℝ) (ψ : I → C(UnitTorus, ℝ)) (ω : Ω) :
    microscopicGaussianPairing φ W ε g (∑ i ∈ s,c i • ψ i) ω =
      ∑ i ∈ s,c i*microscopicGaussianPairing φ W ε g (ψ i) ω := by
  let F (i : I) (x : UnitTorus) := ψ i x*(φ.sample W ε ω x).re
  have hC (i : I) : Continuous (F i) :=
    (ψ i).continuous.mul (Complex.continuous_re.comp (φ.sample W ε ω).continuous)
  have hI (i : I) (_ : i ∈ s) : Integrable (fun x ↦ c i*F i x) :=
    ((hC i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have hEq : (fun x ↦ (∑ i ∈ s,c i • ψ i) x*(φ.sample W ε ω x).re) =
      fun x ↦ ∑ i ∈ s,c i*F i x := by
    funext x
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.sum_mul,F,mul_assoc]
  unfold microscopicGaussianPairing
  rw [hEq,integral_finset_sum _ hI,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  dsimp only [F]
  ring

end FixedMass
