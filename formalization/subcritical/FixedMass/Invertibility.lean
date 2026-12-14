import FixedMass.Model
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-sure invertibility under the constant Gaussian shift

The spectral input is the discrete set of possible poles after the
nonconstant noise is fixed. Independence is expressed by the product law of
the residual noise and its constant coordinate.
-/

open Filter MeasureTheory PAM4D
open scoped ContinuousMap

namespace FixedMass

theorem ae_avoid_countable_sections {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [SFinite ν] [NoAtoms ν]
    {bad : Set (X × Z)} (hbad : MeasurableSet bad)
    (hsections : ∀ᵐ x ∂μ, ∃ poles : Set Z, poles.Countable ∧
      ∀ z, (x, z) ∈ bad → z ∈ poles) :
    ∀ᵐ w ∂μ.prod ν, w ∉ bad := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem hbad.compl).mpr
  filter_upwards [hsections] with x hx
  obtain ⟨poles, hcount, hsubset⟩ := hx
  have hpoles : ∀ᵐ z ∂ν, z ∉ poles := by
    rw [ae_iff]
    simpa only [Set.mem_setOf_eq, not_not, Set.setOf_mem_eq] using hcount.measure_zero ν
  exact hpoles.mono fun z hz hmem => hz (hsubset z hmem)

theorem normalMeasure_noAtoms : NoAtoms uvNormalMeasure :=
  ⟨fun z => (withDensity_absolutelyContinuous _ _) (measure_singleton z)⟩

/-- A standard normal coordinate independent of the residual data avoids
every measurable event with conditionally countable sections. -/
theorem ae_avoid_gaussian_poles {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {rest : Ω → X} {constant : Ω → ℝ}
    (hrest : AEMeasurable rest P) (hconstant : AEMeasurable constant P)
    (hJoint : P.map (fun ω => (rest ω, constant ω)) = (P.map rest).prod uvNormalMeasure)
    {bad : Set (X × ℝ)} (hbad : MeasurableSet bad)
    (hsections : ∀ᵐ x ∂P.map rest, ∃ poles : Set ℝ, poles.Countable ∧
      ∀ z, (x, z) ∈ bad → z ∈ poles) :
    ∀ᵐ ω ∂P, (rest ω, constant ω) ∉ bad := by
  letI : NoAtoms uvNormalMeasure := normalMeasure_noAtoms
  apply ae_of_ae_map (p := fun w => w ∉ bad) (hrest.prodMk hconstant)
  rw [hJoint]
  exact ae_avoid_countable_sections hbad hsections

/-- A scalar shift with nonzero coefficient can fail to be invertible only
where the coordinate hits a rescaled spectral value. The spectral hypothesis
supplies inversion away from those values, and measurability concerns the
failure event itself. -/
theorem ae_domainInverse_of_gaussian_shift {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {rest : Ω → X} {constant : Ω → ℝ}
    (hrest : AEMeasurable rest P) (hconstant : AEMeasurable constant P)
    (hJoint : P.map (fun ω => (rest ω, constant ω)) = (P.map rest).prod uvNormalMeasure)
    (A : X → ℝ → UnitTorusDomain →ₗ[ℂ] UnitTorusL2)
    (hBad : MeasurableSet {w : X × ℝ | ¬ ∃ R : UnitTorusOperator, IsDomainInverse (A w.1 w.2) R})
    {g : ℝ} (hg : g ≠ 0) (eigenvalue : X → ℕ → ℝ)
    (hSpectrum : ∀ᵐ x ∂P.map rest, ∀ z,
      (∀ j, g * z ≠ eigenvalue x j) → ∃ R : UnitTorusOperator, IsDomainInverse (A x z) R) :
    ∀ᵐ ω ∂P, ∃ R : UnitTorusOperator, IsDomainInverse (A (rest ω) (constant ω)) R := by
  let bad : Set (X × ℝ) :=
    {w | ¬ ∃ R : UnitTorusOperator, IsDomainInverse (A w.1 w.2) R}
  have hSections : ∀ᵐ x ∂P.map rest, ∃ poles : Set ℝ, poles.Countable ∧
      ∀ z, (x, z) ∈ bad → z ∈ poles := by
    filter_upwards [hSpectrum] with x hx
    refine ⟨Set.range (fun j => eigenvalue x j / g), Set.countable_range _, ?_⟩
    intro z hz
    by_contra hOutside
    apply hz
    apply hx z
    intro j hj
    apply hOutside
    exact ⟨j, ((eq_div_iff hg).mpr (by simpa only [mul_comm] using hj)).symm⟩
  exact (ae_avoid_gaussian_poles hrest hconstant hJoint hBad hSections).mono
    fun _ h => Classical.not_not.mp h

noncomputable section

local instance unitTorusPositiveInvertibility : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Adding a constant to the mollified field subtracts exactly the scalar
shift \(g z\) from the fixed-mass operator on its common domain. -/
theorem fixedMassOperator_add_constant_mode (m strength ε counterterm z : ℝ)
    (noise : C(UnitTorus, ℂ)) :
    fixedMassOperator m strength ε counterterm (noise + ContinuousMap.const UnitTorus (z : ℂ)) =
      fixedMassOperator m strength ε counterterm noise -
        ((coupling strength ε * z : ℝ) : ℂ) • (torusFreeDomain 1).subtype := by
  have hMul : torusMultiplication (noise + ContinuousMap.const UnitTorus (z : ℂ)) =
      torusMultiplication noise + (z : ℂ) • ContinuousLinearMap.id ℂ UnitTorusL2 := by
    change torusMultiplicationCLM (noise + ContinuousMap.const UnitTorus (z : ℂ)) = _
    rw [map_add, torusMultiplicationCLM_apply, torusMultiplicationCLM_apply, torusMultiplication_const]
  ext u : 1
  simp only [fixedMassOperator_apply, LinearMap.sub_apply, LinearMap.smul_apply, Submodule.subtype_apply,
    hMul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    smul_add, smul_smul, Complex.ofReal_mul]
  abel

theorem coupling_ne_zero_of_unit_cutoff {strength ε : ℝ} (hstrength : 0 < strength)
    (hε : 0 < ε) (hε₁ : ε < 1) : coupling strength ε ≠ 0 := by
  have hOne : 1 < 1 / ε := (lt_div_iff₀ hε).mpr (by simpa only [one_mul] using hε₁)
  exact div_ne_zero hstrength.ne' (Real.sqrt_pos.2 (Real.log_pos hOne)).ne'

/-- Almost-sure invertibility for the concrete operator with a mollified
sample written as its nonconstant part plus the Gaussian constant mode. -/
theorem ae_fixedMassInverse_of_conditioned_spectrum
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
    {rest : Ω → X} {constant : Ω → ℝ}
    (hrest : AEMeasurable rest P) (hconstant : AEMeasurable constant P)
    (hJoint : P.map (fun ω => (rest ω, constant ω)) = (P.map rest).prod uvNormalMeasure)
    {m strength ε counterterm : ℝ} (hstrength : 0 < strength) (hε : 0 < ε) (hε₁ : ε < 1)
    (noise : X → C(UnitTorus, ℂ)) (eigenvalue : X → ℕ → ℝ)
    (hBad : MeasurableSet {w : X × ℝ | ¬ ∃ R : UnitTorusOperator,
      IsDomainInverse (fixedMassOperator m strength ε counterterm
        (noise w.1 + ContinuousMap.const UnitTorus (w.2 : ℂ))) R})
    (hSpectrum : ∀ᵐ x ∂P.map rest, ∀ z, (∀ j, coupling strength ε * z ≠ eigenvalue x j) →
      ∃ R : UnitTorusOperator, IsDomainInverse (fixedMassOperator m strength ε counterterm (noise x) -
        ((coupling strength ε * z : ℝ) : ℂ) • (torusFreeDomain 1).subtype) R) :
    ∀ᵐ ω ∂P, ∃ R : UnitTorusOperator, IsDomainInverse
      (fixedMassOperator m strength ε counterterm
        (noise (rest ω) + ContinuousMap.const UnitTorus (constant ω : ℂ))) R := by
  refine ae_domainInverse_of_gaussian_shift hrest hconstant hJoint
    (fun x z => fixedMassOperator m strength ε counterterm
      (noise x + ContinuousMap.const UnitTorus (z : ℂ)))
    hBad (coupling_ne_zero_of_unit_cutoff hstrength hε hε₁) eigenvalue ?_
  filter_upwards [hSpectrum] with x hx
  intro z hz
  rw [fixedMassOperator_add_constant_mode]
  exact hx z hz

end

end FixedMass
