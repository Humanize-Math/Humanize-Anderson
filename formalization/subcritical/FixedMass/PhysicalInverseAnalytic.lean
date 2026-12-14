import FixedMass.PhysicalInverseComplex

/-! Analyticity and boundary values in the physical constant coordinate. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem differentiableAt_fixedMassResolventPhase_of_inverse
    {I : Type*} (m : ℝ) (hm : 0 < m) (strength ε counterterm g : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (p : C(UnitTorus, ℂ) × ℝ)
    {z : ℂ} (hInv : DifferentiableAt ℂ
      (fun z => fixedMassShiftedInverseVersion m hm strength ε counterterm z p.1) z) :
    DifferentiableAt ℂ (fun z => fixedMassResolventPhase m hm strength ε counterterm z g s w f p) z := by
  unfold fixedMassResolventPhase
  apply Complex.differentiable_exp.differentiableAt.comp z
  apply DifferentiableAt.add _ (differentiableAt_const _)
  apply DifferentiableAt.mul_const
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sum
  intro i _
  apply DifferentiableAt.const_mul
  let probe : UnitTorusOperator →L[ℂ] ℂ :=
    (innerSL ℂ (f i)).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 (f i))
  exact probe.differentiableAt.comp z hInv

/-- The phase conditioned on the orthogonal complement of the constant mode.
The physical resolvent is evaluated at the spectral value (g z). -/
def fixedMassConstantModePhase {I : Type*} (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2)
    (p : C(UnitTorus, ℂ) × ℝ) (z : ℂ) : ℂ :=
  fixedMassResolventPhase m hm strength ε counterterm ((coupling strength ε : ℂ) * z)
    (coupling strength ε) s w f p

theorem differentiableOn_fixedMassConstantModePhase {I : Type*} (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2)
    (p : C(UnitTorus, ℂ) × ℝ) (hReal : ∀ x, conj (p.1 x) = p.1 x)
    (hg : 0 < coupling strength ε) :
    DifferentiableOn ℂ (fixedMassConstantModePhase m hm strength ε counterterm s w f p)
      {z : ℂ | 0 < z.im} := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hz' : (((coupling strength ε : ℝ) : ℂ) * z).im ≠ 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero hg.ne' (show 0 < z.im from hz).ne'
  exact (differentiableAt_fixedMassResolventPhase_of_inverse m hm strength ε counterterm
    (coupling strength ε) s w f p
    (analyticAt_fixedMassShiftedInverseVersion m hm strength ε counterterm p.1 hz' hReal).differentiableAt).comp
      z (differentiableAt_id.const_mul _)

theorem norm_fixedMassResolventPhase_le_one {I : Type*} (m : ℝ) (hm : 0 < m)
    (strength ε counterterm g : ℝ) (hg : 0 < g) {z : ℂ} (hz : 0 < z.im)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : C(UnitTorus, ℂ) × ℝ) (hReal : ∀ x, conj (p.1 x) = p.1 x) :
    ‖fixedMassResolventPhase m hm strength ε counterterm z g s w f p‖ ≤ 1 := by
  have hTerm (i : I) (hi : i ∈ s) :
      ((w i : ℂ) *
        ⟪f i, fixedMassShiftedInverseVersion m hm strength ε counterterm z p.1 (f i)⟫_ℂ).im ≥ 0 := by
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
      fixedMassShiftedInverseVersion_inner_im m hm strength ε counterterm z hz.ne' p.1 hReal (f i)]
    exact mul_nonneg (hw i hi) (mul_nonneg hz.le (sq_nonneg _))
  have hSum :
      (∑ i ∈ s, (w i : ℂ) *
        ⟪f i, fixedMassShiftedInverseVersion m hm strength ε counterterm z p.1 (f i)⟫_ℂ).im ≥ 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_nonneg hTerm
  unfold fixedMassResolventPhase
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.add_re, Complex.mul_re,
    Complex.mul_re (p.2 : ℂ), Complex.I_re, Complex.I_im, mul_zero, mul_zero, mul_one, mul_one,
    Complex.ofReal_im, sub_self, add_zero, zero_sub, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hg.le) hSum)

theorem continuousAt_fixedMassConstantModePhase_real {I : Type*} (m : ℝ) (hm : 0 < m)
    (strength ε counterterm x : ℝ) (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2)
    (p : C(UnitTorus, ℂ) × ℝ)
    (h : IsUnit (fixedMassFactor m hm strength ε counterterm
      (p.1 + ContinuousMap.const UnitTorus (x : ℂ)))) :
    ContinuousAt (fixedMassConstantModePhase m hm strength ε counterterm s w f p) (x : ℂ) :=
  ((differentiableAt_fixedMassResolventPhase_of_inverse m hm strength ε counterterm
    (coupling strength ε) s w f p
    (analyticAt_fixedMassShiftedInverseVersion_real m hm strength ε counterterm x p.1 h).differentiableAt).comp
      (x : ℂ) (differentiableAt_id.const_mul _)).continuousAt

end FixedMass
