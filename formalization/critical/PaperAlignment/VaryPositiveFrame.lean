import PaperAlignment.VaryPositivePoint
import PaperAlignment.VaryEndpointFrame

/-! Continuity of the detector on the full mass line via translation
of the scalar Gaussian coordinate. Agreement on the identity cube
follows by uniqueness of the two-sided operator inverse. -/
noncomputable section
namespace Critical.VaryPositive
open PAM4D FixedMass Readout Modes MeasureTheory Filter Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance positiveFrameFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

namespace Point
private theorem flip_coeff (x : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (unitTorusL2Conjugation x) k =
      conj ((torusOperatorFourierBasis 1).repr x (-k)) := by
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    torusOperatorFourierBasis_apply,torusOperatorFourierBasis_apply,
    ← unitTorusL2Conjugation_inner,unitTorusL2Conjugation_mode,neg_neg]

variable (p : Point)

theorem kinetic_real (u : UnitTorusDomain) :
    p.kinetic.D (unitTorusDomainConjugation u) = unitTorusL2Conjugation (p.kinetic.D u) := by
  have he (k : Grid 4) : matrixSymbol p.G (-k) = matrixSymbol p.G k := by
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [flip_coeff,kinetic,elliptic_repr,elliptic_repr,map_mul,Complex.conj_ofReal,he]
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


variable (q : Point)
def massVersion (x : Ω × ℝ) : Fourier :=
  kernel16 ((p.sample φ W).resolver.inverse (-1) (x.1,x.2 - p.c))

theorem massVersion_measurable : Measurable (p.massVersion φ W) :=
  kernel16_continuous.measurable.comp
    (((p.sample φ W).resolver.inverse_measurable (-1)).comp
      (measurable_fst.prodMk (measurable_snd.sub_const p.c)))


private theorem common_kinetic (hG : p.G = q.G) : p.kinetic = q.kinetic := by
  have he {G H : KineticMatrix} (u : Positive G) (v : Positive H)
      (h : G = H) : elliptic G u = elliptic H v := by
    subst H
    rfl
  exact he _ _ hG

theorem mass_operator (hi : p.i = q.i) (hG : p.G = q.G) (x : Ω × ℝ) :
    shifted (p.sample φ W).A (-1) (x.1,q.c - p.g*x.2 - p.c) =
      shifted (q.sample φ W).A q.g x := by
  have hn : p.noise φ W x = q.noise φ W x := by
    unfold noise g
    rw [hi]
  ext u : 1
  have hu := p.physical φ W x u
  rw [shifted_apply] at hu
  rw [shifted_apply,q.physical,← p.common_kinetic q hG,← hn]
  change (p.sample φ W).A x.1 u - (((-1)*(q.c-p.g*x.2-p.c):ℝ):ℂ) • (u : UnitTorusL2) = _
  rw [sub_eq_iff_eq_add.mp hu,neg_one_mul]
  simp only [Complex.ofReal_neg,Complex.ofReal_sub,sub_smul,neg_smul]
  abel

theorem massLaw_eq (hi : p.i = q.i) (hG : p.G = q.G) :
    q.law φ W = CoarseShift.massLaw P (p.massVersion_measurable φ W) p.g q.c := by
  apply Subtype.ext
  change (normalProduct P : Measure (Ω × ℝ)).map (q.X φ W) =
    (normalProduct P : Measure (Ω × ℝ)).map
      (CoarseShift.massKernel (p.massVersion φ W) p.g q.c)
  apply Measure.map_congr
  filter_upwards [q.ae_inverse φ W] with x hx
  rw [← p.mass_operator φ W q hi hG x] at hx
  exact congrArg kernel16 (hx.unique ((p.sample φ W).resolver.inverse_of_exists hx))


theorem g_positive : 0 < p.g := div_pos p.i.coupling_pos (Real.sqrt_pos.mpr p.i.length_pos)

end Point

structure Frame where
  i : Cutoff
  G : KineticMatrix
  pos : Positive G

namespace Frame
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (p : Frame) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def point (c : ℝ) : Point := ⟨p.i,c,p.G,p.pos⟩

def law (c : ℝ) : Law := (p.point c).law φ W

def value (c : ℝ) (x : Ω) : UnitTorusOperator :=
  (p.point c).directInverse (φ.sample W p.i.ε x)

theorem inverse_valid (c : ℝ) :
    ∀ᵐ x ∂(P : Measure Ω),
      IsDomainInverse ((p.point c).operator (φ.sample W p.i.ε x)) (p.value φ W c x) :=
  (p.point c).original_inverse φ W

theorem law_eq (c : ℝ) :
    (P : Measure Ω).map (fun x => kernel16 (p.value φ W c x)) =
      (p.law φ W c : Measure Fourier) :=
  (p.point c).original_law φ W

theorem at_one (h : p.G = 1) (c : ℝ) : p.law φ W c = physicalLaw φ W p.i c :=
  (p.point c).identity_law φ W h

theorem real_symmetric (c : ℝ) :
    ∀ᵐ x ∂(p.law φ W c : Measure Fourier), RealSymmetric x :=
  (p.point c).reality φ W

theorem positive (c : ℝ) : 0 < score (p.law φ W c) := by
  by_contra he
  have hz := score_ae_zero _ he
  rw [← p.law_eq φ W c] at hz
  obtain ⟨x,hx,hx'⟩ := ((p.inverse_valid φ W c).and
    (ae_of_ae_map (p := fun v => v = 0)
      ((p.point c).original_measurable φ W).aemeasurable hz)).exists
  exact kernel16_ne_zero hx hx'

def g := coupling p.i.strength p.i.ε

theorem g_pos : 0 < p.g := (p.point 0).g_positive

theorem mass_law (c : ℝ) :
    p.law φ W c = CoarseShift.massLaw P ((p.point 0).massVersion_measurable φ W) p.g c := by
  exact (p.point 0).massLaw_eq φ W (p.point c) rfl rfl

theorem score_change (c d : ℝ) :
    |score (p.law φ W (c+d)) - score (p.law φ W c)| ≤
      2 * GaussianShift.peak * |d/p.g| := by
  rw [p.mass_law φ W (c+d),p.mass_law φ W c]
  let K := (p.point 0).massVersion_measurable φ W
  have hz := CoarseShift.mass_translate P K p.g_pos.ne' c 0
  rw [add_zero,zero_div,neg_zero] at hz
  rw [CoarseShift.mass_translate P K p.g_pos.ne',hz]
  simpa only [abs_neg] using CoarseShift.test P _ detector_cont.measurable
    (fun x => by simpa only [Real.norm_eq_abs] using detector_bound x) (-(d/p.g))

theorem continuous_score : Continuous (score ∘ p.law φ W) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h : Continuous (fun x : ℝ => 2 * GaussianShift.peak * |(x-c)/p.g|) := by fun_prop
  have ht := h.tendsto c
  simp only [sub_self,zero_div,abs_zero,mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun x => ?_) ht
  rw [Real.norm_eq_abs]
  simpa only [Function.comp_apply,show c+(x-c)=x by ring] using p.score_change φ W c (x-c)

def referenceMass := center (score ∘ p.law φ W)

theorem center_one (h : p.G = 1) :
    p.referenceMass φ W = Critical.referenceMass φ W p.i := by
  rw [referenceMass,funext (p.at_one φ W h)]
  rfl


theorem recorded_law (q : VaryEndpoint.Frame) (hi : p.i = q.i) (hG : p.G = q.G) (c : ℝ) :
    p.law φ W c = q.law φ W c := by
  have he : (p.point c).kinetic.D = (q.point c).kinetic.D := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [Point.kinetic,Record.Point.kinetic,elliptic_repr,matrixKinetic_repr]
    change (matrixSymbol p.G k:ℂ) * _ = (matrixSymbol q.G k:ℂ) * _
    rw [hG]
  have ho (f : FieldSample) : (p.point c).operator f = (q.point c).operator f := by
    rw [Point.operator,Record.Point.operator,he]
    simp only [point,VaryEndpoint.Frame.point,VaryEndpoint.Frame.atMass,hi]
  apply ProbabilityMeasure.toMeasure_injective
  rw [← q.law_eq φ W c]
  symm
  apply (p.point c).law_of_inverse φ W
  filter_upwards [q.inverse_valid φ W c] with ω hω
  rw [ho]
  change IsDomainInverse ((q.point c).operator (φ.sample W p.i.ε ω)) _
  rw [hi]
  exact hω

theorem recorded_center (q : VaryEndpoint.Frame) (hi : p.i = q.i) (hG : p.G = q.G) :
    p.referenceMass φ W = q.referenceMass φ W := by
  rw [referenceMass,VaryEndpoint.Frame.referenceMass,funext (p.recorded_law φ W q hi hG)]

end Frame
end Critical.VaryPositive
