import FixedMass.Invertibility
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! A Borel version of the inverse on the physical Fourier domain. -/

open Function MeasureTheory PAM4D Set
open scoped ContinuousMap

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

scoped instance unitTorusNoiseMeasurable : MeasurableSpace C(UnitTorus, ℂ) := borel _
scoped instance unitTorusNoiseBorel : BorelSpace C(UnitTorus, ℂ) := ⟨rfl⟩

/-- The bounded part of the microscopic operator after subtracting the free generator. -/
def fixedMassPerturbation (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) :
    UnitTorusOperator :=
  (counterterm : ℂ) • 1 - torusScaledNoiseOperator (coupling strength ε : ℂ) noise

theorem fixedMassOperator_eq_bare_add_bounded (m strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) (f : UnitTorusDomain) :
    fixedMassOperator m strength ε counterterm noise f =
      bareDomainOperator m f + fixedMassPerturbation strength ε counterterm noise f := by
  have h := fixedMassOperator_apply m strength ε counterterm noise f
  simp only [bareDomainOperator, fixedMassPerturbation, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Submodule.subtype_apply, torusScaledNoiseOperator,
    torusMultiplicationCLM_apply] at h ⊢
  rw [h]
  abel

/-- The bounded factor of (A) under the free Green coordinate on its domain. -/
def fixedMassFactor (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) : UnitTorusOperator :=
  1 + fixedMassPerturbation strength ε counterterm noise * bareGreen m hm

theorem fixedMassFactor_apply (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) (f : UnitTorusL2) :
    fixedMassFactor m hm strength ε counterterm noise f =
      fixedMassOperator m strength ε counterterm noise
        ⟨bareGreen m hm f, (bareGreen_isDomainInverse m hm).inDomain f⟩ := by
  rw [fixedMassOperator_eq_bare_add_bounded, (bareGreen_isDomainInverse m hm).apply_inverse]
  rfl

/-- The inverse equals zero off the open set where the bounded factor is invertible. -/
def fixedMassInverseVersion (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) : UnitTorusOperator :=
  bareGreen m hm * Ring.inverse (fixedMassFactor m hm strength ε counterterm noise)

theorem fixedMassInverseVersion_isDomainInverse (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (h : IsUnit (fixedMassFactor m hm strength ε counterterm noise)) :
    IsDomainInverse (fixedMassOperator m strength ε counterterm noise)
      (fixedMassInverseVersion m hm strength ε counterterm noise) := by
  let G := bareGreen m hm
  let B := fixedMassFactor m hm strength ε counterterm noise
  let A := fixedMassOperator m strength ε counterterm noise
  have hG := bareGreen_isDomainInverse m hm
  change IsUnit B at h
  change IsDomainInverse A (G * Ring.inverse B)
  refine ⟨fun f => hG.inDomain (Ring.inverse B f), ?_, ?_⟩
  · intro f
    change A ⟨G (Ring.inverse B f), hG.inDomain _⟩ = f
    rw [← fixedMassFactor_apply]
    exact congrArg (fun T : UnitTorusOperator => T f) (Ring.mul_inverse_cancel B h)
  · intro f
    have hFact : B (bareDomainOperator m f) = A f := by
      rw [fixedMassFactor_apply]
      exact congrArg A (Subtype.ext (hG.inverse_apply f))
    rw [← hFact]
    change G ((Ring.inverse B * B) (bareDomainOperator m f)) = ↑f
    rw [Ring.inverse_mul_cancel B h]
    exact hG.inverse_apply f

theorem fixedMassFactor_isUnit_of_domainInverse (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) {R : UnitTorusOperator}
    (hR : IsDomainInverse (fixedMassOperator m strength ε counterterm noise) R) :
    IsUnit (fixedMassFactor m hm strength ε counterterm noise) := by
  let A := fixedMassOperator m strength ε counterterm noise
  let B := fixedMassFactor m hm strength ε counterterm noise
  let G := bareGreen m hm
  have hG := bareGreen_isDomainInverse m hm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y hxy
    have hP := congrArg R hxy
    change R (fixedMassFactor m hm strength ε counterterm noise x) =
      R (fixedMassFactor m hm strength ε counterterm noise y) at hP
    rw [fixedMassFactor_apply, fixedMassFactor_apply, hR.inverse_apply, hR.inverse_apply] at hP
    have hSub : (⟨G x, hG.inDomain x⟩ : UnitTorusDomain) = ⟨G y, hG.inDomain y⟩ :=
      Subtype.ext hP
    exact (hG.apply_inverse x).symm.trans
      ((congrArg (bareDomainOperator m) hSub).trans (hG.apply_inverse y))
  · intro y
    let f : UnitTorusDomain := ⟨R y, hR.inDomain y⟩
    refine ⟨bareDomainOperator m f, ?_⟩
    change fixedMassFactor m hm strength ε counterterm noise (bareDomainOperator m f) = y
    rw [fixedMassFactor_apply]
    exact (congrArg A (Subtype.ext (hG.inverse_apply f))).trans (hR.apply_inverse y)

theorem fixedMassInverseVersion_eq (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (noise : C(UnitTorus, ℂ)) {R : UnitTorusOperator}
    (hR : IsDomainInverse (fixedMassOperator m strength ε counterterm noise) R) :
    fixedMassInverseVersion m hm strength ε counterterm noise = R :=
  (fixedMassInverseVersion_isDomainInverse m hm strength ε counterterm noise
    (fixedMassFactor_isUnit_of_domainInverse m hm strength ε counterterm noise hR)).unique hR

theorem continuous_fixedMassFactor (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) :
    Continuous (fixedMassFactor m hm strength ε counterterm) :=
  continuous_const.add
    ((continuous_const.sub (continuous_torusScaledNoiseOperator _)).mul continuous_const)

theorem measurable_unitTorusOperator_inverse :
    Measurable (Ring.inverse : UnitTorusOperator → UnitTorusOperator) := by
  classical
  let s : Set UnitTorusOperator := {T | IsUnit T}
  have hInv : ContinuousOn (Ring.inverse : UnitTorusOperator → UnitTorusOperator) s := by
    intro T hT
    obtain ⟨u, rfl⟩ := hT
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have hPiece := hInv.measurable_piecewise (g := fun _ => (0 : UnitTorusOperator))
    continuousOn_const (Units.isOpen (R := UnitTorusOperator)).measurableSet
  have hEq : s.piecewise Ring.inverse (fun _ => 0) = (Ring.inverse : UnitTorusOperator → UnitTorusOperator) := by
    funext T
    by_cases h : IsUnit T
    · exact piecewise_eq_of_mem s _ _ (show T ∈ s from h)
    · rw [piecewise_eq_of_not_mem s _ _ (show T ∉ s from h), Ring.inverse, dif_neg h]
  rw [hEq] at hPiece
  exact hPiece

theorem measurable_fixedMassInverseVersion (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) :
    Measurable (fixedMassInverseVersion m hm strength ε counterterm) := by
  have hMul : Continuous (fun T => bareGreen m hm * T) := continuous_const.mul continuous_id
  exact hMul.measurable.comp
    (measurable_unitTorusOperator_inverse.comp
      (continuous_fixedMassFactor m hm strength ε counterterm).measurable)

/-- Failure of invertibility of a continuous noise sample is a Borel event. -/
theorem measurableSet_fixedMassInverse_failure (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) :
    MeasurableSet {noise : C(UnitTorus, ℂ) | ¬ ∃ R : UnitTorusOperator,
      IsDomainInverse (fixedMassOperator m strength ε counterterm noise) R} := by
  have hop : IsOpen {noise : C(UnitTorus, ℂ) | IsUnit (fixedMassFactor m hm strength ε counterterm noise)} :=
    (Units.isOpen (R := UnitTorusOperator)).preimage (continuous_fixedMassFactor m hm strength ε counterterm)
  convert hop.measurableSet.compl using 1
  ext noise
  change (¬ ∃ R : UnitTorusOperator, IsDomainInverse (fixedMassOperator m strength ε counterterm noise) R)
    ↔ ¬ IsUnit (fixedMassFactor m hm strength ε counterterm noise)
  exact not_congr ⟨fun ⟨R, hR⟩ => fixedMassFactor_isUnit_of_domainInverse m hm strength ε counterterm noise hR,
    fun h => ⟨fixedMassInverseVersion m hm strength ε counterterm noise,
      fixedMassInverseVersion_isDomainInverse m hm strength ε counterterm noise h⟩⟩

end FixedMass
