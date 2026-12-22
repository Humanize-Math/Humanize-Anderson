import Critical.Resolver
import Critical.GapStart
import Critical.NodeMeasurable
import FixedMass.PhysicalInverseCompact

/-!
# Measurable shifted inverses for random principal operators

The lower-order term is allowed to be merely measurable on each vector.
Its norm determines a scalar shift by a countable dense test. The gap
then holds at every sample, and the shifted resolvent factors through
the compact free inverse.
-/

noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

private theorem compact_of_principal {T : Hamiltonian} {R : Operator}
    (d : Principal T) (hi : IsDomainInverse T R) : IsCompactOperator R := by
  let B : Operator := (d.c:ℂ)⁻¹ • (1-d.V*R)
  have hc : (d.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr d.pos.ne'
  have he : R = bareGreen 1 zero_lt_one * B := by
    ext f : 1
    let u : UnitTorusDomain := ⟨R f,hi.inDomain f⟩
    have hu : (d.c:ℂ) • bareDomainOperator 1 u + d.V (R f) = f :=
      (d.lowerOrder u).symm.trans (hi.apply_inverse f)
    have hb : B f = bareDomainOperator 1 u := by
      change (d.c:ℂ)⁻¹ • (f - d.V (R f)) = _
      rw [← eq_sub_of_add_eq hu,inv_smul_smul₀ hc]
    rw [ContinuousLinearMap.mul_apply,hb]
    exact ((bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply u).symm
  rw [he]
  exact (isCompactOperator_bareGreen 1 zero_lt_one).comp_clm B

variable {Z : Type*} [MeasurableSpace Z] {A : Z → Hamiltonian}
    (d : RandomPrincipal A)

private def translateBy (z : Z) := 2+‖d.V z‖

private theorem translateBy_measurable : Measurable (translateBy d) :=
  measurable_const.add (RandomPrincipal.measurable_norm d.V d.measurable_apply)

private def translated (z : Z) : Hamiltonian :=
  A z + ((translateBy d z:ℂ) • (1:Operator)).toLinearMap.comp UnitTorusDomain.subtype

private theorem translated_apply (z : Z) (u : UnitTorusDomain) :
    translated d z u = A z u + (translateBy d z:ℂ) • (u:UnitTorusL2) := rfl

private def translated_principal : RandomPrincipal (translated d) where
  c := d.c
  pos := d.pos
  V z := d.V z + (translateBy d z:ℂ) • (1:Operator)
  measurable_apply u := by
    letI := separableSpace_unitTorusL2
    have hs : Continuous (fun t : ℝ => (t:ℂ) • u) :=
      Complex.continuous_ofReal.smul continuous_const
    exact (d.measurable_apply u).add (hs.measurable.comp (translateBy_measurable d))
  lowerOrder z u := by
    rw [translated_apply,d.lowerOrder,add_assoc,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

private theorem translated_lower (z : Z) (u : UnitTorusDomain) :
    ‖(u:UnitTorusL2)‖^2 ≤ (⟪translated d z u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hh := Screen.kinetic_coeff (d.principal z) (r := 0) d.pos.le u
  rw [zero_mul,zero_sub] at hh
  change -(‖d.V z‖*‖(u:UnitTorusL2)‖^2) ≤ (⟪A z u,(u:UnitTorusL2)⟫_ℂ).re at hh
  rw [translated_apply,inner_add_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,
    Complex.re_ofReal_mul,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u:UnitTorusL2)).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_re,show algebraMap ℝ ℝ ‖(u:UnitTorusL2)‖ = ‖(u:UnitTorusL2)‖ by rfl,
    translateBy]
  linarith only [hh,sq_nonneg ‖(u:UnitTorusL2)‖]

private theorem translated_solve (z : Z) :
    ∃ R : Operator, IsDomainInverse (translated d z) R ∧ ‖R‖ ≤ 1 :=
  ((translated_principal d).principal z).solve zero_lt_one
    (fun u => by rw [one_mul]; exact translated_lower d z u)

private def translated_inverse (z : Z) := (translated_solve d z).choose

private theorem translated_spec (z : Z) :
    IsDomainInverse (translated d z) (translated_inverse d z) :=
  (translated_solve d z).choose_spec.1

variable (hs : ∀ z (x y : UnitTorusDomain),
  ⟪A z x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),A z y⟫_ℂ)

include hs in
private theorem translated_source (z : Z) : Source (translated_inverse d z) := by
  let R := translated_inverse d z
  have hi : IsDomainInverse (translated d z) R := translated_spec d z
  refine ⟨⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,?_⟩,
    compact_of_principal ((translated_principal d).principal z) hi,?_⟩
  · have hsym (x y : UnitTorusDomain) :
        ⟪translated d z x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),translated d z y⟫_ℂ := by
      rw [translated_apply,translated_apply,inner_add_left,inner_add_right,
        inner_smul_left,inner_smul_right,Complex.conj_ofReal,hs z]
    intro f g
    have he := hsym ⟨R f,hi.inDomain f⟩ ⟨R g,hi.inDomain g⟩
    rw [hi.apply_inverse,hi.apply_inverse] at he
    exact he.symm
  · intro f
    have hb := translated_lower d z ⟨R f,hi.inDomain f⟩
    rw [hi.apply_inverse] at hb
    change 0 ≤ (⟪R f,f⟫_ℂ).re
    rw [← inner_conj_symm,Complex.conj_re]
    exact (sq_nonneg _).trans hb
  · intro f g h
    have he : (⟨R f,hi.inDomain f⟩ : UnitTorusDomain) = ⟨R g,hi.inDomain g⟩ := Subtype.ext h
    rw [← hi.apply_inverse f,← hi.apply_inverse g,he]

/-- Every sample has a measurable compact resolvent after a positive
shift depending only on the norm of the bounded part. -/
def resolver : Resolver A where
  shift := translateBy d
  ms := translateBy_measurable d
  R := translated_inverse d
  mr := (translated_principal d).inverse_measurable (translated_spec d)
  source := translated_source d hs
  eqn := translated_spec d

@[simp] theorem resolver_shift (z : Z) : (resolver d hs).shift z = 2+‖d.V z‖ := rfl

theorem resolver_norm (z : Z) : ‖(resolver d hs).R z‖ ≤ 1 :=
  (translated_solve d z).choose_spec.2

end Critical.Modes
