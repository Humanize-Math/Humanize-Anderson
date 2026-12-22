import Critical.NodeMeasurable
import FixedMass.PhysicalInverseSpectrum

/-!
# A Borel real-axis inverse at a random coarse operator

Use the compact Fourier factorization on the common physical domain.
The basis is used pointwise to establish injectivity and density of the
range. Neither a choice of basis nor a random spectral gap enters the
definition of the measurable version.
-/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

private abbrev G := bareGreen 1 zero_lt_one

section Factor
variable {T : Hamiltonian} (p : Principal T)

private def inverseFactor : Operator := 1 + ((p.c:ℂ)⁻¹ • p.V) * G

private theorem inverseFactor_apply (u : UnitTorusDomain) :
    inverseFactor p (bareDomainOperator 1 u) = (p.c:ℂ)⁻¹ • T u := by
  have hc : (p.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.pos.ne'
  change bareDomainOperator 1 u + (p.c:ℂ)⁻¹ • p.V (G (bareDomainOperator 1 u)) = _
  rw [G,(bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply,p.lowerOrder,
    smul_add,inv_smul_smul₀ hc]

private theorem inverseFactor_green (x : UnitTorusL2) :
    inverseFactor p x = (p.c:ℂ)⁻¹ •
      T ⟨G x,(bareGreen_isDomainInverse 1 zero_lt_one).inDomain x⟩ := by
  rw [← inverseFactor_apply,(bareGreen_isDomainInverse 1 zero_lt_one).apply_inverse]

private theorem inverseFactor_unit
    (hs : ∀ x y : UnitTorusDomain, ⟪T x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),T y⟫_ℂ)
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → ℝ)
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, T ⟨v j,mem j⟩ = (t j:ℂ) • v j)
    (hn : ∀ j, t j ≠ 0) : IsUnit (inverseFactor p) := by
  have hc : (p.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.pos.ne'
  have ht (j) : (t j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn j)
  have hi : Function.Injective T := by
    intro x y he
    apply Subtype.ext
    apply v.repr.injective
    ext j
    have h := congrArg (fun z : UnitTorusL2 => ⟪v j,z⟫_ℂ) he
    change ⟪(⟨v j,mem j⟩ : UnitTorusDomain).val,T x⟫_ℂ =
      ⟪(⟨v j,mem j⟩ : UnitTorusDomain).val,T y⟫_ℂ at h
    rw [← hs,← hs,eig,inner_smul_left,inner_smul_left,Complex.conj_ofReal] at h
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact mul_left_cancel₀ (ht j) h
  have hg := bareGreen_isDomainInverse 1 zero_lt_one
  have hinj : Function.Injective (inverseFactor p) := by
    intro x y he
    rw [inverseFactor_green,inverseFactor_green] at he
    have hu := hi (smul_right_injective _ (inv_ne_zero hc) he)
    exact (hg.apply_inverse x).symm.trans
      ((congrArg (bareDomainOperator 1) hu).trans (hg.apply_inverse y))
  have hd : (LinearMap.range (inverseFactor p).toLinearMap).topologicalClosure = ⊤ := by
    rw [eq_top_iff,← v.dense_span]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    let u : UnitTorusDomain := ⟨v j,mem j⟩
    refine ⟨(t j:ℂ)⁻¹ • (p.c:ℂ) • bareDomainOperator 1 u,?_⟩
    change inverseFactor p ((t j:ℂ)⁻¹ • (p.c:ℂ) • bareDomainOperator 1 u) = v j
    rw [map_smul,map_smul,inverseFactor_apply,smul_inv_smul₀ hc]
    exact (congrArg (fun z => (t j:ℂ)⁻¹ • z) (eig j)).trans (inv_smul_smul₀ (ht j) _)
  have hcomp := (isCompactOperator_bareGreen 1 zero_lt_one).clm_comp ((p.c:ℂ)⁻¹ • p.V)
  have ha := identity_add_compact_antilipschitz _ hcomp hinj
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ((inverseFactor p).bijective_iff_dense_range_and_antilipschitz.mpr ⟨hd,ha⟩)

private theorem factor_solution (hu : IsUnit (inverseFactor p)) :
    IsDomainInverse T ((p.c:ℂ)⁻¹ • (G * Ring.inverse (inverseFactor p))) := by
  have hg := bareGreen_isDomainInverse 1 zero_lt_one
  let B := inverseFactor p
  have hd (f : UnitTorusL2) : (p.c:ℂ)⁻¹ • G (Ring.inverse B f) ∈ UnitTorusDomain :=
    UnitTorusDomain.smul_mem _ (hg.inDomain _)
  refine ⟨hd,?_,?_⟩
  · intro f
    change T ((p.c:ℂ)⁻¹ • (⟨G (Ring.inverse B f),hg.inDomain _⟩ : UnitTorusDomain)) = f
    rw [map_smul,← inverseFactor_green p]
    exact congrArg (fun S : Operator => S f) (Ring.mul_inverse_cancel B hu)
  · intro u
    change (p.c:ℂ)⁻¹ • G (Ring.inverse B (T u)) = (u:UnitTorusL2)
    rw [← map_smul,← map_smul,← inverseFactor_apply p]
    change G ((Ring.inverse B * B) (bareDomainOperator 1 u)) = (u:UnitTorusL2)
    rw [Ring.inverse_mul_cancel B hu]
    exact hg.inverse_apply u

end Factor

variable {Z : Type*} [MeasurableSpace Z] {A : Z → Hamiltonian}
    (d : RandomPrincipal A)

def randomInverse (z : Z) : Operator :=
  (d.c:ℂ)⁻¹ • boundedPerturbedDomainInverse 1 zero_lt_one ((d.c:ℂ)⁻¹ • d.V z)

theorem measurable_randomInverse : Measurable (randomInverse d) := by
  let V (z : Z) := (d.c:ℂ)⁻¹ • d.V z
  have hm (u : UnitTorusL2) : Measurable (fun z => V z u) := by
    have hs : Continuous (fun v : UnitTorusL2 => (d.c:ℂ)⁻¹ • v) :=
      continuous_const.smul continuous_id
    exact hs.measurable.comp (d.measurable_apply u)
  have hb := measurable_boundedPerturbedDomainInverse_of_apply_envelope
    1 zero_lt_one V (fun z => ‖V z‖) (RandomPrincipal.measurable_norm V hm) (fun _ => le_rfl) hm
  have h : Continuous (fun S : Operator => (d.c:ℂ)⁻¹ • S) := continuous_const.smul continuous_id
  exact h.measurable.comp hb

theorem randomInverse_spec
    (hs : ∀ z (x y : UnitTorusDomain),
      ⟪A z x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),A z y⟫_ℂ)
    (v : Z → HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → Z → ℝ)
    (mem : ∀ z j, v z j ∈ UnitTorusDomain)
    (eig : ∀ z j, A z ⟨v z j,mem z j⟩ = (t j z:ℂ) • v z j)
    (z : Z) (hn : ∀ j, t j z ≠ 0) : IsDomainInverse (A z) (randomInverse d z) :=
  factor_solution (d.principal z)
    (inverseFactor_unit (d.principal z) (hs z) (v z) (fun j => t j z) (mem z) (eig z) hn)

/-- At an actual zero eigenvalue the version is the zero operator. -/
theorem randomInverse_zero (z : Z) (x : UnitTorusDomain) (hx : (x:UnitTorusL2) ≠ 0)
    (hz : A z x = 0) : randomInverse d z = 0 := by
  let p := d.principal z
  have hn : ¬ IsUnit (inverseFactor p) := by
    intro hu
    have hi := factor_solution p hu
    have h := hi.inverse_apply x
    rw [hz,map_zero] at h
    exact hx h.symm
  change (d.c:ℂ)⁻¹ • (G * Ring.inverse (inverseFactor p)) = (0 : Operator)
  rw [Ring.inverse_non_unit _ hn,mul_zero,smul_zero]

include d in
/-- Interface for the measurable spectral record. The two spectral
regularity assumptions are not needed for this particular version. -/
theorem exists_randomInverse
    (hs : ∀ z (x y : UnitTorusDomain),
      ⟪A z x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),A z y⟫_ℂ)
    (v : Z → HilbertBasis ℕ ℂ UnitTorusL2) (t : ℕ → Z → ℝ)
    (_mt : ∀ j, Measurable (t j))
    (_ht : ∀ z, Tendsto (fun j => t j z) atTop atTop)
    (mem : ∀ z j, v z j ∈ UnitTorusDomain)
    (eig : ∀ z j, A z ⟨v z j,mem z j⟩ = (t j z:ℂ) • v z j) :
    ∃ R : Z → Operator, Measurable R ∧
      ∀ z, (∀ j, t j z ≠ 0) → IsDomainInverse (A z) (R z) :=
  ⟨randomInverse d,measurable_randomInverse d,randomInverse_spec d hs v t mem eig⟩

end Critical.Modes
