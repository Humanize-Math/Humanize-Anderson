import Critical.ContactMean

/-! The kernel of the weak mean is real on the whole product torus.
Reality of the original screened operator is the only random input. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

open Seed Shield.Alarm


private theorem conjugate_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation f) k =
      conj ((torusOperatorFourierBasis 1).repr f (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    torusOperatorFourierBasis_apply,← inner_unitTorusL2Conjugation,
    unitTorusL2Conjugation_mode,neg_neg]

private theorem even_symbol (G : KineticMatrix) (k : Grid 4) :
    matrixSymbol G (-k) = matrixSymbol G k := by
  simp only [matrixSymbol,matrixForm,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_mul,neg_neg]



variable (ha : y.a = matrixHeat b.G b.cube) (hr : ∀ ω, Reflects (y.T ω))

include ha in
theorem reserved_real {c : ℝ} (hc : c ≤ 1/4) : PreservesReal (y.reserved hc) := by
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [conjugate_repr,reserved,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    conjugate_repr,map_mul,Complex.conj_ofReal]
  simp only [remainder,ha,matrixHeat,even_symbol,frequency,gridPoint,Pi.neg_apply,Int.cast_neg,
    mul_neg,neg_sq]

include ha hr in
theorem unsmoothed_real (ω : Ω) : PreservesReal (Stay.potential y.unsmoothed y.S ω) := by
  have hK : PreservesReal (y.a.shortGreen y.s) := by
    intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [conjugate_repr,shortGreen,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      conjugate_repr,map_mul,Complex.conj_ofReal]
    simp only [ha,matrixHeat,even_symbol]
  have hG : PreservesReal (y.G ω) := by
    intro v
    have hh := (y.inverse ω).inverse_apply
      (unitTorusDomainConjugation ⟨y.G ω v,(y.inverse ω).inDomain v⟩)
    rw [hr ω,(y.inverse ω).apply_inverse] at hh
    exact hh.symm
  intro v
  simp only [Stay.potential,unsmoothed,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sub_apply,unitTorusL2Conjugation_smul,map_neg,map_sub,
    Complex.conj_ofReal,hG v,hK v]

include ha hr in
theorem expected_real (z : UnitTorus × UnitTorus) :
    ((y.expected Q b z).re:ℂ) = y.expected Q b z := by
  have hM : PreservesReal (y.rawSource Q b).M := by
    intro v
    rw [Source.M_apply,Source.M_apply,
      ← unitTorusL2Conjugation.integral_comp_comm ((y.rawSource Q b).integrable_apply v)]
    exact integral_congr_ae (.of_forall fun ω => y.unsmoothed_real Q b ha hr ω v)
  refine physicalHeatSmoothedKernel_real_of_conjugation y.strip_pos (y.meanCore Q b) ?_ z.1 z.2
  intro v
  let h₀ : (0:ℝ) ≤ 1/4 := by norm_num
  have hs := y.reserved_real Q b ha h₀
  simp only [meanCore,ContinuousLinearMap.mul_apply,hs _,hM _]

end Critical.Trajectory.FirstContact.Contact
