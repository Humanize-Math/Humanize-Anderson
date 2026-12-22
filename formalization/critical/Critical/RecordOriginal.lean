import Critical.RecordLaw

/-!
# The coarse law on the original white noise space

Only the constant mode was replaced in the product construction. A
single measurable inverse on continuous fields allows both descriptions
to be compared. Its values on poles play no role. Outside the measurable
pole set the equality of inverses follows on the common Fourier domain.
-/
noncomputable section
namespace Critical.Record.Point
open PAM4D FixedMass Readout MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private def project : C(ℂ,ℂ) :=
  ⟨fun z => (z.re:ℂ),Complex.continuous_ofReal.comp Complex.continuous_re⟩

private def realField (f : FieldSample) := project.comp f

private theorem realField_fixed {f : FieldSample} (hf : ∀ x, (f x).im = 0) :
    realField f = f := by
  ext x
  exact Complex.ext rfl (hf x).symm

variable {N L : ℝ} (p : Point N L)

/-- Extend to all continuous complex samples by taking the real part.
This leaves both the original and the resampled fields fixed. -/
def direct : Sample FieldSample where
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

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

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
    rw [kinetic,matrixKinetic_repr,bareDomainOperator_repr,hG,matrixSymbol_one]
  have ho (f : FieldSample) :
      p.operator f = fixedMassOperator 1 p.i.strength p.i.ε (p.c-1) f := by
    ext u : 1
    rw [operator,he,LinearMap.add_apply,fixedMassOperator_eq_bare_add_bounded]
    rfl
  apply Subtype.ext
  exact (p.law_of_inverse φ W (R := Critical.inverse φ W p.i p.c)
    ((inverse_valid φ W p.i p.c).mono (fun ω hω => by rw [ho]; exact hω))).symm


end Critical.Record.Point

