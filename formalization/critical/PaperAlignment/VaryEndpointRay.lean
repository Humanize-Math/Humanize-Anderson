import PaperAlignment.VaryEndpointLimit

/-! Exact law transport on rays of the positive kinetic cone. The law
of the full kernel, not just its individual matrix elements, is scaled. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace
local instance endpointRayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000

def dilate (a : ℝ) (μ : Law) : Law :=
  μ.map (show Continuous (fun x : Fourier => a • x) by fun_prop).measurable.aemeasurable

theorem kernel_smul (a : ℝ) (R : UnitTorusOperator) :
    kernel16 ((a:ℂ) • R) = a • kernel16 R := by
  ext k
  rw [kernel16_apply,lp.coeFn_smul,Pi.smul_apply,kernel16_apply,torusOperatorKernelCoeff,
    ContinuousLinearMap.smul_apply,inner_smul_right,torusOperatorKernelCoeff,
    Complex.real_smul]
  ring

theorem ray_form (a : ℝ) (x : Coordinates 4) :
    matrixForm (a • (1:KineticMatrix)) x = a * squareSum x := by
  rw [← matrixForm_one]
  simp only [matrixForm,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem ray_det {a : ℝ} (_ha : 0 < a) :
    Real.sqrt (a • (1:KineticMatrix)).det = a^2 := by
  rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
    show a^4 = (a^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

theorem ray_normalize (i : Cutoff) {a : ℝ} (ha : 0 < a) :
    (normalize i (a • (1:KineticMatrix))).strength = i.strength/a := by
  have hp : 0 < Real.sqrt (a • (1:KineticMatrix)).det := (ray_det ha).symm ▸ pow_pos ha 2
  rw [normalize,dif_pos hp]
  change i.strength / Real.sqrt (Real.sqrt (a • (1:KineticMatrix)).det) = _
  rw [ray_det ha,Real.sqrt_sq ha.le]

namespace Frame
variable (p : Frame) {a : ℝ}

theorem kinetic_ray (hG : p.G = a • (1:KineticMatrix)) (c : ℝ) (u : UnitTorusDomain) :
    (p.point c).kinetic.D u =
      (a:ℂ) • bareDomainOperator 1 u + (1-(a:ℂ)) • (u:UnitTorusL2) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Record.Point.kinetic,matrixKinetic_repr,map_add,map_smul,map_smul,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_smul,
    Pi.smul_apply,bareDomainOperator_repr]
  change ((matrixSymbol p.G k:ℝ):ℂ) * _ = _
  rw [hG,matrixSymbol,ray_form]
  simp only [massiveFrequency,frequency,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,smul_eq_mul]
  ring

theorem operator_ray (hG : p.G = a • (1:KineticMatrix)) (ha : 0 < a)
    (c : ℝ) (ξ : FieldSample) (u : UnitTorusDomain) :
    (p.point c).operator ξ u =
      (a:ℂ) • fixedMassOperator 1 (normalize p.i p.G).strength p.i.ε (c/a-1) ξ u := by
  have hae : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hg : (a:ℂ) * (coupling (normalize p.i p.G).strength p.i.ε:ℂ) = (p.g:ℂ) := by
    rw [hG,ray_normalize _ ha,g,coupling,coupling,← Complex.ofReal_mul]
    congr 1
    rw [← mul_div_assoc,mul_div_cancel₀ _ ha.ne']
  have hc : (a:ℂ) * ((c/a-1:ℝ):ℂ) = c - (a:ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,mul_sub,mul_one,
      mul_div_cancel₀ _ hae]
  rw [Record.Point.operator_apply, p.kinetic_ray hG]
  change _ + ((c-1:ℝ):ℂ) • (u : UnitTorusL2) - (p.g:ℂ) • torusMultiplication ξ u =
    (a:ℂ) • (bareDomainOperator 1 u + ((c/a-1:ℝ):ℂ) • (u : UnitTorusL2) -
      (coupling (normalize p.i p.G).strength p.i.ε:ℂ) • torusMultiplication ξ u)
  rw [smul_sub,smul_add,smul_smul,smul_smul,hg,hc,Complex.ofReal_sub,Complex.ofReal_one,
    sub_smul,sub_smul,sub_smul]
  abel

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem inverse_ray (hG : p.G = a • (1:KineticMatrix)) (ha : 0 < a) (c : ℝ) :
    ∀ᵐ ω ∂(P : Measure Ω), p.value φ W c ω =
      ((a⁻¹:ℝ):ℂ) • inverse φ W (normalize p.i p.G) (c/a) ω := by
  filter_upwards [p.inverse_valid φ W c,
    Critical.inverse_valid φ W (normalize p.i p.G) (c/a)] with ω hj hk
  let R := inverse φ W (normalize p.i p.G) (c/a) ω
  ext f : 1
  let v : UnitTorusDomain := ⟨R f,hk.inDomain f⟩
  have he : fixedMassOperator 1 (normalize p.i p.G).strength (normalize p.i p.G).ε
      (c/a-1) (φ.sample W (normalize p.i p.G).ε ω) v = f := hk.apply_inverse f
  rw [normalize_ε] at he
  have hu := hj.inverse_apply v
  rw [p.operator_ray hG ha,show fixedMassOperator 1 (normalize p.i p.G).strength p.i.ε
    (c/a-1) (φ.sample W p.i.ε ω) v = f from he,map_smul] at hu
  rw [ContinuousLinearMap.smul_apply,show inverse φ W (normalize p.i p.G) (c/a) ω f =
    (v:UnitTorusL2) from rfl,← hu,smul_smul,Complex.ofReal_inv,inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr ha.ne'),one_smul]

theorem law_ray (hG : p.G = a • (1:KineticMatrix)) (ha : 0 < a) (c : ℝ) :
    p.law φ W c = dilate a⁻¹ (physicalLaw φ W (normalize p.i p.G) (c/a)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [← p.law_eq φ W c,dilate,physicalLaw,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,Measure.map_map
      (show Continuous (fun x : Fourier => a⁻¹ • x) by fun_prop).measurable
      (kernel_measurable φ W _ _)]
  apply Measure.map_congr
  filter_upwards [p.inverse_ray φ W hG ha c] with ω hω
  rw [hω,kernel_smul]
  rfl

end Frame
end Critical.VaryEndpoint
