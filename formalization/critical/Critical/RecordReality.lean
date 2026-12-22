import Critical.RecordOriginal
import Critical.Reality

/-! The Fourier realization of an anisotropic record is real and
symmetric. This gives the real projection at every change of anchor. -/
noncomputable section
namespace Critical.Record.Point
open PAM4D FixedMass Readout MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private theorem flip_coeff (x : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation x) k =
      conj ((torusOperatorFourierBasis 1).repr x (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,torusOperatorFourierBasis_apply,
    ← unitTorusL2Conjugation_inner,unitTorusL2Conjugation_mode,neg_neg]

variable {N L : ℝ} (p : Point N L)

theorem kinetic_real (u : UnitTorusDomain) :
    p.kinetic.D (unitTorusDomainConjugation u) = unitTorusL2Conjugation (p.kinetic.D u) := by
  have he (k : Grid 4) : matrixSymbol p.G (-k) = matrixSymbol p.G k := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [flip_coeff,kinetic,matrixKinetic_repr,matrixKinetic_repr,map_mul,Complex.conj_ofReal,he]
  exact congrArg (fun z : ℂ => (matrixSymbol p.G k:ℂ)*z) (flip_coeff _ k)

theorem commutes (f : FieldSample) (hr : ∀ x, conj (f x) = f x)
    (u : UnitTorusDomain) :
    p.operator f (unitTorusDomainConjugation u) = unitTorusL2Conjugation (p.operator f u) := by
  change p.kinetic.D (unitTorusDomainConjugation u) +
    (((p.c-1:ℝ):ℂ) • unitTorusL2Conjugation (u:UnitTorusL2) -
      (p.g:ℂ) • torusMultiplication f (unitTorusL2Conjugation u)) =
    unitTorusL2Conjugation (p.kinetic.D u + (((p.c-1:ℝ):ℂ) • (u:UnitTorusL2) -
      (p.g:ℂ) • torusMultiplication f u))
  rw [p.kinetic_real,map_add,map_sub,unitTorusL2Conjugation_smul,
    unitTorusL2Conjugation_smul,Complex.conj_ofReal,Complex.conj_ofReal,
    unitTorusL2Conjugation_torusMultiplication f hr]

theorem real_kernel {f : FieldSample} (hr : ∀ x, conj (f x) = f x)
    {R : Operator} (hi : IsDomainInverse (p.operator f) R) :
    RealSymmetric (kernel16 R) := by
  have he (v : UnitTorusL2) : R (unitTorusL2Conjugation v) =
      unitTorusL2Conjugation (R v) := by
    have hh := hi.inverse_apply (unitTorusDomainConjugation ⟨R v,hi.inDomain v⟩)
    rw [p.commutes f hr,hi.apply_inverse] at hh
    exact hh
  have hs (u v : UnitTorusDomain) :
      ⟪p.operator f u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),p.operator f v⟫_ℂ := by
    simp only [operator,LinearMap.add_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
      Submodule.subtype_apply,inner_add_left,inner_add_right,p.kinetic.symm,
      fixedMassPerturbation_inner_symmetric _ _ _ _ hr]
  intro k l
  have h₁ : factor 16 (-k,-l) = factor 16 (k,l) := by
    simp only [factor,energy,frequency,gridPoint,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sq]
  have h₂ : factor 16 (l,k) = factor 16 (k,l) := by
    unfold factor energy
    rw [add_right_comm]
  simp only [kernel16_apply,torusOperatorKernelCoeff,h₁,h₂,map_mul,Complex.conj_ofReal]
  constructor
  · rw [← unitTorusL2Conjugation_mode k,← unitTorusL2Conjugation_mode l,
      he,unitTorusL2Conjugation_inner]
  · rw [inner_conj_symm,domainInverse_inner_symmetric hi hs]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem reality : ∀ᵐ x ∂(p.law φ W : Measure Fourier), RealSymmetric x := by
  rw [← p.original_law φ W]
  apply (ae_map_iff (p.original_measurable φ W).aemeasurable
    isClosed_realSymmetric.measurableSet).mpr
  filter_upwards [p.original_inverse φ W] with ω hω
  exact p.real_kernel (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W p.i.ε ω x)) hω

end Critical.Record.Point
