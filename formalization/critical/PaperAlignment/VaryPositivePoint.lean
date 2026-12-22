import PaperAlignment.VaryPositiveSystem
import Critical.RecordOriginal

/-! The physical inverse for a fixed arbitrary positive definite
kinetic matrix with an unrestricted mass and arbitrary admissible cutoff.
The countable-pole and measurable resampling arguments use the abstract
resolver exactly as on the small cube. -/
noncomputable section
namespace Critical.VaryPositive
open PAM4D FixedMass Readout Modes MeasureTheory Filter ProbabilityTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance positivePointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Point where
  i : Cutoff
  c : ℝ
  G : KineticMatrix
  pos : Positive G

namespace Point
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (p : Point) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def g := coupling p.i.strength p.i.ε

def kinetic := elliptic p.G p.pos

def sample : System Ω where
  ref := p.kinetic
  V ω := fixedMassPerturbation p.i.strength p.i.ε (p.c-1) (residual φ W p.i ω)
  meas u := by
    have hm : Continuous (fixedMassPerturbation p.i.strength p.i.ε (p.c-1)) :=
      continuous_const.sub (continuous_torusScaledNoiseOperator _)
    exact (hm.measurable.comp (residual_measurable φ W p.i)).apply_continuousLinearMap u
  symm ω := fixedMassPerturbation_inner_symmetric _ _ _ _ (fun x =>
    Complex.conj_eq_iff_im.mpr (by simp [residual,φ.sample_real W p.i.ε ω x]))

def noise (x : Ω × ℝ) :=
  torusScaledNoiseOperator (p.g:ℂ) (Resampling.field φ W p.i x)

theorem shift_noise (x : Ω × ℝ) :
    (p.sample φ W).V x.1 =
      ((p.c-1:ℝ):ℂ) • (1:Operator) - p.noise φ W x + ((p.g*x.2:ℝ):ℂ) • (1:Operator) := by
  change fixedMassPerturbation p.i.strength p.i.ε (p.c-1) (residual φ W p.i x.1) = _
  unfold fixedMassPerturbation noise Resampling.field torusScaledNoiseOperator
  rw [map_add,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply,torusMultiplication_const,
    smul_add,smul_smul,Complex.ofReal_mul]
  change ((p.c-1:ℝ):ℂ) • (1:Operator) -
    (p.g:ℂ) • torusMultiplication (residual φ W p.i x.1) =
    ((p.c-1:ℝ):ℂ) • (1:Operator) - ((p.g:ℂ) • torusMultiplication (residual φ W p.i x.1) +
      ((p.g:ℂ)*(x.2:ℂ)) • (1:Operator)) + ((p.g:ℂ)*(x.2:ℂ)) • (1:Operator)
  abel

theorem physical (x : Ω × ℝ) (u : UnitTorusDomain) :
    shifted (p.sample φ W).A p.g x u =
      p.kinetic.D u + ((p.c-1:ℝ):ℂ) • (u:UnitTorusL2) - p.noise φ W x u := by
  rw [shifted_apply,System.apply,p.shift_noise,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  change p.kinetic.D u + _ - _ = _
  abel


def X (x : Ω × ℝ) : Fourier := kernel16 ((p.sample φ W).resolver.inverse p.g x)

theorem X_measurable : Measurable (p.X φ W) :=
  kernel16_continuous.measurable.comp ((p.sample φ W).resolver.inverse_measurable p.g)

def law : Law := (normalProduct P).map (p.X_measurable φ W).aemeasurable

theorem X_law : (normalProduct P : Measure (Ω × ℝ)).map (p.X φ W) =
    (p.law φ W : Measure Fourier) := rfl

theorem ae_inverse :
    ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)),
      IsDomainInverse (shifted (p.sample φ W).A p.g x) ((p.sample φ W).resolver.inverse p.g x) :=
  (p.sample φ W).resolver.ae_inverse P
    (coupling_ne_zero_of_unit_cutoff p.i.coupling_pos p.i.positive p.i.small)


private def project : C(ℂ,ℂ) :=
  ⟨fun z => (z.re:ℂ),Complex.continuous_ofReal.comp Complex.continuous_re⟩

private def realField (f : FieldSample) := project.comp f

private theorem realField_fixed {f : FieldSample} (hf : ∀ x, (f x).im = 0) :
    realField f = f := by
  ext x
  exact Complex.ext rfl (hf x).symm



/-- Extend to all continuous complex samples by taking the real part.
This leaves both the original and the resampled fields fixed. -/
def direct : System FieldSample where
  ref := p.kinetic
  V f := fixedMassPerturbation p.i.strength p.i.ε (p.c-1) (realField f)
  meas u := by
    have hm : Continuous (fixedMassPerturbation p.i.strength p.i.ε (p.c-1)) :=
      continuous_const.sub (continuous_torusScaledNoiseOperator _)
    have hr : Continuous realField := ContinuousMap.continuous_postcomp project
    exact (hm.comp hr).measurable.apply_continuousLinearMap u
  symm f := fixedMassPerturbation_inner_symmetric _ _ _ _ (fun x =>
    Complex.conj_eq_iff_im.mpr (Complex.ofReal_im _))

/-- The measured physical operator on an arbitrary field. -/
def operator (f : FieldSample) : Hamiltonian :=
  p.kinetic.D +
    (fixedMassPerturbation p.i.strength p.i.ε (p.c-1) f).toLinearMap.comp UnitTorusDomain.subtype

theorem operator_apply (f : FieldSample) (u : UnitTorusDomain) :
    p.operator f u = p.kinetic.D u + ((p.c-1:ℝ):ℂ) • (u : UnitTorusL2) -
      torusScaledNoiseOperator (p.g:ℂ) f u := by
  change p.kinetic.D u + (((p.c-1:ℝ):ℂ) • (u : UnitTorusL2) -
    torusScaledNoiseOperator (p.g:ℂ) f u) = _
  abel

theorem direct_eq {f : FieldSample} (hf : ∀ x, (f x).im = 0) :
    shifted p.direct.A 0 (f,0) = p.operator f := by
  have he : p.direct.A f = p.operator (realField f) := rfl
  simp only [shifted,he,zero_mul,Complex.ofReal_zero,zero_smul,sub_zero,realField_fixed hf]

def directInverse (f : FieldSample) : Operator := p.direct.resolver.inverse 0 (f,0)

theorem directInverse_measurable : Measurable p.directInverse :=
  (p.direct.resolver.inverse_measurable 0).comp (measurable_id.prodMk measurable_const)


private theorem resampled (x : Ω × ℝ) :
    shifted p.direct.A 0 (Resampling.field φ W p.i x,0) =
      shifted (p.sample φ W).A p.g x := by
  have hr (y) : (Resampling.field φ W p.i x y).im = 0 := by
    simp [Resampling.field,residual,φ.sample_real W p.i.ε x.1 y]
  rw [p.direct_eq hr]
  ext u : 1
  rw [operator_apply,p.physical]
  rfl

theorem ae_direct_eq :
    ∀ᵐ x ∂(normalProduct P : Measure (Ω × ℝ)),
      p.directInverse (Resampling.field φ W p.i x) = (p.sample φ W).resolver.inverse p.g x := by
  filter_upwards [p.ae_inverse φ W] with x hx
  rw [← p.resampled φ W x] at hx
  exact (p.direct.resolver.inverse_of_exists hx).unique hx

/-- The unresampled random inverse is a genuine two-sided inverse
almost surely. Transfer the Borel exceptional event rather than asking
for measurability of a predicate quantified over the Fourier domain. -/
theorem original_inverse :
    ∀ᵐ ω ∂(P : Measure Ω),
      IsDomainInverse (p.operator (φ.sample W p.i.ε ω)) (p.directInverse (φ.sample W p.i.ε ω)) := by
  let good (f : FieldSample) := (f,(0:ℝ)) ∉ p.direct.resolver.poles 0
  have hm : MeasurableSet {f | good f} :=
    (p.direct.resolver.measurable_poles 0).compl.preimage (measurable_id.prodMk measurable_const)
  have he : ∀ᵐ f ∂(P : Measure Ω).map (φ.sample W p.i.ε), good f := by
    rw [← Resampling.field_law φ W p.i,ae_map_iff
      (Resampling.field_measurable φ W p.i).aemeasurable hm]
    filter_upwards [p.ae_inverse φ W] with x hx
    rw [← p.resampled φ W x] at hx
    exact p.direct.resolver.outside_of_inverse hx
  filter_upwards [ae_of_ae_map (φ.measurable_sample W p.i.ε).aemeasurable he] with ω hω
  rw [← p.direct_eq (φ.sample_real W p.i.ε ω)]
  exact p.direct.resolver.inverse_of_outside 0 _ hω

def original (ω : Ω) : Fourier := kernel16 (p.directInverse (φ.sample W p.i.ε ω))

theorem original_measurable : Measurable (p.original φ W) :=
  kernel16_continuous.measurable.comp
    (p.directInverse_measurable.comp (φ.measurable_sample W p.i.ε))

theorem original_law : (P : Measure Ω).map (p.original φ W) = (p.law φ W : Measure Fourier) := by
  let F := kernel16 ∘ p.directInverse
  have hm : Measurable F := kernel16_continuous.measurable.comp p.directInverse_measurable
  change (P : Measure Ω).map (F ∘ φ.sample W p.i.ε) = _
  rw [← Measure.map_map hm (φ.measurable_sample W p.i.ε),← Resampling.field_law φ W p.i,
    Measure.map_map hm (Resampling.field_measurable φ W p.i),← p.X_law φ W]
  exact Measure.map_congr ((p.ae_direct_eq φ W).mono fun _ h => congrArg kernel16 h)

/-- Any other almost surely valid inverse gives the same kernel law. -/
theorem law_of_inverse {R : Ω → Operator}
    (hi : ∀ᵐ ω ∂(P : Measure Ω), IsDomainInverse (p.operator (φ.sample W p.i.ε ω)) (R ω)) :
    (P : Measure Ω).map (fun ω => kernel16 (R ω)) = (p.law φ W : Measure Fourier) := by
  rw [← p.original_law φ W]
  apply Measure.map_congr
  filter_upwards [hi,p.original_inverse φ W] with ω hR hω
  exact congrArg kernel16 (hR.unique hω)

/-- At the identity matrix the recorded point has exactly the physical
finite-cutoff law used in the theorem statement. -/
theorem identity_law (hG : p.G = 1) : p.law φ W = physicalLaw φ W p.i p.c := by
  have he : p.kinetic.D = bareDomainOperator 1 := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [kinetic,elliptic_repr,bareDomainOperator_repr,hG,matrixSymbol_one]
  have ho (f : FieldSample) :
      p.operator f = fixedMassOperator 1 p.i.strength p.i.ε (p.c-1) f := by
    ext u : 1
    rw [operator,he,LinearMap.add_apply,fixedMassOperator_eq_bare_add_bounded]
    rfl
  apply Subtype.ext
  exact (p.law_of_inverse φ W (R := Critical.inverse φ W p.i p.c)
    ((inverse_valid φ W p.i p.c).mono (fun ω hω => by rw [ho]; exact hω))).symm



end Point
end Critical.VaryPositive
