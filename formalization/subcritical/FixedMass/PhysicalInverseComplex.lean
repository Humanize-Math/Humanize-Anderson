import FixedMass.PhysicalInverseSpectrum

/-! Borel nonreal resolvents with the coercive operator norm bound. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Subtract a complex spectral value from (A) on the same Fourier domain. -/
def fixedMassShiftedOperator (m strength ε counterterm : ℝ) (z : ℂ)
    (noise : C(UnitTorus, ℂ)) : UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  fixedMassOperator m strength ε counterterm noise - z • (torusFreeDomain 1).subtype

private def shiftedPerturbation (strength ε counterterm : ℝ) (z : ℂ)
    (noise : C(UnitTorus, ℂ)) : UnitTorusOperator :=
  fixedMassPerturbation strength ε counterterm noise - z • 1

private def shiftedFactor (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (z : ℂ) (noise : C(UnitTorus, ℂ)) : UnitTorusOperator :=
  1 + shiftedPerturbation strength ε counterterm z noise * bareGreen m hm

private theorem shiftedFactor_apply (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (z : ℂ) (noise : C(UnitTorus, ℂ)) (f : UnitTorusL2) :
    shiftedFactor m hm strength ε counterterm z noise f =
      fixedMassShiftedOperator m strength ε counterterm z noise
        ⟨bareGreen m hm f, (bareGreen_isDomainInverse m hm).inDomain f⟩ := by
  simp only [fixedMassShiftedOperator, LinearMap.sub_apply, LinearMap.smul_apply,
    Submodule.subtype_apply, fixedMassOperator_eq_bare_add_bounded,
    (bareGreen_isDomainInverse m hm).apply_inverse, shiftedFactor, shiftedPerturbation,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
  abel

/-- The imaginary part of the shifted quadratic form on the common domain. -/
theorem fixedMassShiftedOperator_inner_im (m strength ε counterterm : ℝ) (z : ℂ)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) (f : UnitTorusDomain) :
    (⟪(f : UnitTorusL2), fixedMassShiftedOperator m strength ε counterterm z noise f⟫_ℂ).im =
      -(z.im * ‖(f : UnitTorusL2)‖ ^ 2) := by
  let u := (f : UnitTorusL2)
  let A := fixedMassOperator m strength ε counterterm noise
  have hSym : ⟪A f,u⟫_ℂ = ⟪u,A f⟫_ℂ :=
    fixedMassOperator_inner_symmetric m strength ε counterterm noise hReal f f
  have hRe : (⟪u,A f⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (A f) u).trans hSym)
  have hSelf : ⟪u,u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪u,u⟫_ℂ = RCLike.ofReal (‖u‖ ^ 2)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  change (⟪u,A f - z • u⟫_ℂ).im = _
  rw [inner_sub_right, inner_smul_right, hSelf]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    hRe, mul_zero, zero_add, zero_sub]
  rfl

/-- The imaginary part of a resolvent quadratic form controls the entire
inverse, with the absolute value of the spectral height. -/
theorem fixedMassShiftedOperator_norm_lower (m strength ε counterterm : ℝ) (z : ℂ)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) (f : UnitTorusDomain) :
    |z.im| * ‖(f : UnitTorusL2)‖ ≤ ‖fixedMassShiftedOperator m strength ε counterterm z noise f‖ := by
  let u := (f : UnitTorusL2)
  let Az := fixedMassShiftedOperator m strength ε counterterm z noise
  have hIm : (⟪u,Az f⟫_ℂ).im = -(z.im * ‖u‖ ^ 2) :=
    fixedMassShiftedOperator_inner_im m strength ε counterterm z noise hReal f
  have hBound := (Complex.abs_im_le_norm (⟪u,Az f⟫_ℂ)).trans
    (norm_inner_le_norm (𝕜 := ℂ) u (Az f))
  rw [hIm, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)] at hBound
  by_cases hu : u = 0
  · change |z.im| * ‖u‖ ≤ ‖Az f‖
    simp [hu]
  have huPos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  change |z.im| * ‖u‖ ≤ ‖Az f‖
  apply le_of_mul_le_mul_right _ huPos
  simpa only [pow_two, mul_assoc, mul_comm (‖Az f‖)] using hBound

private theorem shiftedFactor_injective (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (z : ℂ) (hz : z.im ≠ 0) (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) :
    Injective (shiftedFactor m hm strength ε counterterm z noise) := by
  let G := bareGreen m hm
  let B := shiftedFactor m hm strength ε counterterm z noise
  have hG := bareGreen_isDomainInverse m hm
  intro x y heq
  have hzero : B (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact heq
  let u : UnitTorusDomain := ⟨G (x - y), hG.inDomain (x - y)⟩
  have hL := fixedMassShiftedOperator_norm_lower m strength ε counterterm z noise hReal u
  have hZeroShift : fixedMassShiftedOperator m strength ε counterterm z noise u = 0 :=
    (shiftedFactor_apply m hm strength ε counterterm z noise (x - y)).symm.trans hzero
  rw [hZeroShift, norm_zero] at hL
  have hu : (u : UnitTorusL2) = 0 := by
    by_contra hn
    exact not_lt_of_ge hL (mul_pos (abs_pos.2 hz) (norm_pos_iff.mpr hn))
  apply sub_eq_zero.mp
  have hInj := torusFreeResolvent_injective (L := 1) (m : ℂ) (by exact_mod_cast hm)
  exact hInj (show G (x - y) = G 0 from hu.trans G.map_zero.symm)

private theorem shiftedPerturbation_conj_adjoint (strength ε counterterm : ℝ)
    (z : ℂ) (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x)
    (x y : UnitTorusL2) :
    ⟪shiftedPerturbation strength ε counterterm z noise x,y⟫_ℂ =
      ⟪x,shiftedPerturbation strength ε counterterm (conj z) noise y⟫_ℂ := by
  simp only [shiftedPerturbation, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    fixedMassPerturbation_inner_symmetric _ _ _ _ hReal]

private theorem shiftedFactor_isUnit (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (z : ℂ) (hz : z.im ≠ 0) (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) :
    IsUnit (shiftedFactor m hm strength ε counterterm z noise) := by
  let V := shiftedPerturbation strength ε counterterm z noise
  let V' := shiftedPerturbation strength ε counterterm (conj z) noise
  have hInj := shiftedFactor_injective m hm strength ε counterterm z hz noise hReal
  have hInj' := shiftedFactor_injective m hm strength ε counterterm
    (conj z) (by simpa only [Complex.conj_im, neg_ne_zero] using hz) noise hReal
  exact isUnit_one_add_compactFactor (bareGreen m hm) V V' (isCompactOperator_bareGreen m hm)
    (bareGreen_inner_symmetric m hm)
    (shiftedPerturbation_conj_adjoint strength ε counterterm z noise hReal) hInj hInj'

/-- Borel realization of the shifted resolvent. -/
def fixedMassShiftedInverseVersion (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (z : ℂ) (noise : C(UnitTorus, ℂ)) : UnitTorusOperator :=
  bareGreen m hm * Ring.inverse (shiftedFactor m hm strength ε counterterm z noise)

theorem fixedMassShiftedInverseVersion_zero (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) :
    fixedMassShiftedInverseVersion m hm strength ε counterterm 0 noise =
      fixedMassInverseVersion m hm strength ε counterterm noise := by
  simp [fixedMassShiftedInverseVersion, shiftedFactor, shiftedPerturbation,
    fixedMassInverseVersion, fixedMassFactor]

private theorem shiftedFactor_eq_fixedMassFactor_add_constant
    (m : ℝ) (hm : 0 < m) (strength ε counterterm x : ℝ) (noise : C(UnitTorus, ℂ)) :
    shiftedFactor m hm strength ε counterterm ((coupling strength ε : ℂ) * (x : ℂ)) noise =
      fixedMassFactor m hm strength ε counterterm
        (noise + ContinuousMap.const UnitTorus (x : ℂ)) := by
  ext f : 1
  rw [shiftedFactor_apply, fixedMassFactor_apply, fixedMassOperator_add_constant_mode]
  simp only [fixedMassShiftedOperator, Complex.ofReal_mul]

theorem fixedMassShiftedInverseVersion_mul_constant (m : ℝ) (hm : 0 < m)
    (strength ε counterterm x : ℝ) (noise : C(UnitTorus, ℂ)) :
    fixedMassShiftedInverseVersion m hm strength ε counterterm
        ((coupling strength ε : ℂ) * (x : ℂ)) noise =
      fixedMassInverseVersion m hm strength ε counterterm
        (noise + ContinuousMap.const UnitTorus (x : ℂ)) := by
  rw [fixedMassShiftedInverseVersion,
    shiftedFactor_eq_fixedMassFactor_add_constant m hm strength ε counterterm x noise]
  rfl

private theorem analyticAt_fixedMassShiftedInverseVersion_of_unit
    (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) {z : ℂ}
    (h : IsUnit (shiftedFactor m hm strength ε counterterm z noise)) :
    AnalyticAt ℂ (fun w => fixedMassShiftedInverseVersion m hm strength ε counterterm w noise) z := by
  have hB : AnalyticAt ℂ (fun w => shiftedFactor m hm strength ε counterterm w noise) z := by
    unfold shiftedFactor shiftedPerturbation
    apply analyticAt_const.add
    apply AnalyticAt.mul _ analyticAt_const
    apply analyticAt_const.sub
    exact analyticAt_id.fun_smul analyticAt_const
  have hI : AnalyticAt ℂ Ring.inverse (shiftedFactor m hm strength ε counterterm z noise) := by
    let u := h.unit
    rw [← h.unit_spec]
    exact analyticAt_inverse u
  exact analyticAt_const.mul (hI.comp (f := fun w =>
    shiftedFactor m hm strength ε counterterm w noise) hB)

theorem analyticAt_fixedMassShiftedInverseVersion (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ)) {z : ℂ}
    (hz : z.im ≠ 0) (hReal : ∀ x, conj (noise x) = noise x) :
    AnalyticAt ℂ (fun w => fixedMassShiftedInverseVersion m hm strength ε counterterm w noise) z :=
  analyticAt_fixedMassShiftedInverseVersion_of_unit m hm strength ε counterterm noise
    (shiftedFactor_isUnit m hm strength ε counterterm z hz noise hReal)

theorem analyticAt_fixedMassShiftedInverseVersion_real (m : ℝ) (hm : 0 < m)
    (strength ε counterterm x : ℝ) (noise : C(UnitTorus, ℂ))
    (h : IsUnit (fixedMassFactor m hm strength ε counterterm
      (noise + ContinuousMap.const UnitTorus (x : ℂ)))) :
    AnalyticAt ℂ (fun w => fixedMassShiftedInverseVersion m hm strength ε counterterm w noise)
      ((coupling strength ε : ℂ) * (x : ℂ)) := by
  apply analyticAt_fixedMassShiftedInverseVersion_of_unit
  rwa [shiftedFactor_eq_fixedMassFactor_add_constant]

theorem measurable_fixedMassShiftedInverseVersion (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (z : ℂ) :
    Measurable (fixedMassShiftedInverseVersion m hm strength ε counterterm z) := by
  have hB : Continuous (shiftedFactor m hm strength ε counterterm z) :=
    continuous_const.add (((continuous_const.sub (continuous_torusScaledNoiseOperator _)).sub
      continuous_const).mul continuous_const)
  have hMul : Continuous (fun T => bareGreen m hm * T) := continuous_const.mul continuous_id
  exact hMul.measurable.comp (measurable_unitTorusOperator_inverse.comp hB.measurable)

/-- Every nonreal spectral value admits an inverse on the physical domain. -/
theorem fixedMassShiftedInverseVersion_isDomainInverse (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) :
    IsDomainInverse (fixedMassShiftedOperator m strength ε counterterm z noise)
      (fixedMassShiftedInverseVersion m hm strength ε counterterm z noise) := by
  let G := bareGreen m hm
  let B := shiftedFactor m hm strength ε counterterm z noise
  let A := fixedMassShiftedOperator m strength ε counterterm z noise
  have hG := bareGreen_isDomainInverse m hm
  have h : IsUnit B := shiftedFactor_isUnit m hm strength ε counterterm z hz noise hReal
  change IsDomainInverse A (G * Ring.inverse B)
  refine ⟨fun f => hG.inDomain (Ring.inverse B f), ?_, ?_⟩
  · intro f
    change A ⟨G (Ring.inverse B f), hG.inDomain _⟩ = f
    rw [← shiftedFactor_apply]
    exact congrArg (fun T : UnitTorusOperator => T f) (Ring.mul_inverse_cancel B h)
  · intro f
    have hFact : B (bareDomainOperator m f) = A f := by
      rw [shiftedFactor_apply]
      exact congrArg A (Subtype.ext (hG.inverse_apply f))
    rw [← hFact]
    change G ((Ring.inverse B * B) (bareDomainOperator m f)) = ↑f
    rw [Ring.inverse_mul_cancel B h]
    exact hG.inverse_apply f

theorem norm_fixedMassShiftedInverseVersion_le (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) :
    ‖fixedMassShiftedInverseVersion m hm strength ε counterterm z noise‖ ≤ |z.im|⁻¹ := by
  let R := fixedMassShiftedInverseVersion m hm strength ε counterterm z noise
  have hR := fixedMassShiftedInverseVersion_isDomainInverse m hm strength ε counterterm z hz noise hReal
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg _))
  intro f
  have h := fixedMassShiftedOperator_norm_lower m strength ε counterterm z noise hReal
    ⟨R f,hR.inDomain f⟩
  rw [hR.apply_inverse f] at h
  exact (le_inv_mul_iff₀ (abs_pos.2 hz)).2 h

theorem fixedMassShiftedInverseVersion_inner_im (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) (f : UnitTorusL2) :
    (⟪f, fixedMassShiftedInverseVersion m hm strength ε counterterm z noise f⟫_ℂ).im =
      z.im * ‖fixedMassShiftedInverseVersion m hm strength ε counterterm z noise f‖ ^ 2 := by
  let R := fixedMassShiftedInverseVersion m hm strength ε counterterm z noise
  have hR := fixedMassShiftedInverseVersion_isDomainInverse m hm strength ε counterterm z hz noise hReal
  have hIm := fixedMassShiftedOperator_inner_im m strength ε counterterm z noise hReal
    ⟨R f,hR.inDomain f⟩
  rw [hR.apply_inverse f] at hIm
  change (⟪f, R f⟫_ℂ).im = _
  rw [← inner_conj_symm (𝕜 := ℂ) f (R f), Complex.conj_im, hIm, neg_neg]

theorem norm_fixedMassShiftedInverseVersion_phase_le (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (z : ℂ) (hz : 0 < z.im)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x) (f : UnitTorusL2)
    {g : ℝ} (hg : 0 < g) :
    ‖Complex.exp ((((g⁻¹ : ℝ) : ℂ) *
      ⟪f, fixedMassShiftedInverseVersion m hm strength ε counterterm z noise f⟫_ℂ) * Complex.I)‖
      ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, fixedMassShiftedInverseVersion_inner_im m hm strength ε counterterm z
      hz.ne' noise hReal f]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hg.le) (mul_nonneg hz.le (sq_nonneg _)))

/-- Resolvent identity between two operators on the common Fourier domain,
at a shift (z) and a valid real inverse. -/
theorem shiftedDomainInverse_sub_eq {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    {R S : UnitTorusOperator} (hR : IsDomainInverse A R) {z : ℂ}
    (hS : IsDomainInverse (A - z • (torusFreeDomain 1).subtype) S) :
    S - R = z • (S * R) := by
  ext f : 1
  let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
  have h := hS.inverse_apply u
  change S (A u - z • R f) = R f at h
  rw [hR.apply_inverse f, map_sub, map_smul] at h
  change S f - R f = z • S (R f)
  calc
    S f - R f = S f - (S f - z • S (R f)) := congrArg (fun v => S f - v) h.symm
    _ = _ := sub_sub_cancel _ _

/-- Vertical shifts decrease the norm compared with a valid real inverse.
The proof uses symmetry on the common domain and does not require the
real operator to be positive. -/
theorem norm_verticalDomainInverse_le {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (hSym : ∀ u v : UnitTorusDomain, ⟪A u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),A v⟫_ℂ)
    {R S : UnitTorusOperator} (hR : IsDomainInverse A R) {z : ℂ} (hz : z.re = 0)
    (hS : IsDomainInverse (A - z • (torusFreeDomain 1).subtype) S) :
    ‖S‖ ≤ ‖R‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R)
  intro f
  let u : UnitTorusDomain := ⟨S f,hS.inDomain f⟩
  have hIm : (⟪A u,(u : UnitTorusL2)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (u : UnitTorusL2) (A u)).trans (hSym u u).symm)
  have hRe : (⟪A u,z • (u : UnitTorusL2)⟫_ℂ).re = 0 := by
    rw [inner_smul_right, Complex.mul_re, hz, hIm, mul_zero, zero_mul, sub_zero]
  have hEq : A u - z • (u : UnitTorusL2) = f := hS.apply_inverse f
  have hNorm := norm_sub_sq (𝕜 := ℂ) (A u) (z • (u : UnitTorusL2))
  change ‖A u - z • (u : UnitTorusL2)‖ ^ 2 = ‖A u‖ ^ 2 -
    2 * (⟪A u,z • (u : UnitTorusL2)⟫_ℂ).re + ‖z • (u : UnitTorusL2)‖ ^ 2 at hNorm
  rw [hEq, hRe, mul_zero, sub_zero] at hNorm
  have hLe : ‖A u‖ ≤ ‖f‖ := by
    nlinarith [sq_nonneg ‖z • (u : UnitTorusL2)‖, norm_nonneg (A u), norm_nonneg f]
  calc
    ‖S f‖ = ‖R (A u)‖ := (congrArg norm (hR.inverse_apply u)).symm
    _ ≤ ‖R‖ * ‖A u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖R‖ * ‖f‖ := mul_le_mul_of_nonneg_left hLe (norm_nonneg R)

theorem norm_verticalDomainInverse_sub_le {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (hSym : ∀ u v : UnitTorusDomain, ⟪A u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),A v⟫_ℂ)
    {R S : UnitTorusOperator} (hR : IsDomainInverse A R) {z : ℂ} (hz : z.re = 0)
    (hS : IsDomainInverse (A - z • (torusFreeDomain 1).subtype) S) :
    ‖S - R‖ ≤ ‖z‖ * ‖R‖ ^ 2 := by
  rw [shiftedDomainInverse_sub_eq hR hS, pow_two]
  calc
    ‖z • (S * R)‖ ≤ ‖z‖ * ‖S * R‖ := norm_smul_le z (S * R)
    _ ≤ ‖z‖ * (‖S‖ * ‖R‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le S R) (norm_nonneg z)
    _ ≤ ‖z‖ * (‖R‖ * ‖R‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (norm_verticalDomainInverse_le hSym hR hz hS) (norm_nonneg R))
      (norm_nonneg z)

theorem norm_fixedMassShiftedInverseVersion_sub_le (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (noise : C(UnitTorus, ℂ)) (hReal : ∀ x, conj (noise x) = noise x)
    {R : UnitTorusOperator} (hR : IsDomainInverse (fixedMassOperator m strength ε counterterm noise) R) :
    ‖fixedMassShiftedInverseVersion m hm strength ε counterterm ((σ : ℂ) * Complex.I) noise - R‖ ≤
      σ * ‖R‖ ^ 2 := by
  have hz : ((σ : ℂ) * Complex.I).im ≠ 0 := by simpa [Complex.mul_im] using hσ.ne'
  have hS := fixedMassShiftedInverseVersion_isDomainInverse m hm strength ε counterterm
    _ hz noise hReal
  simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hσ.le] using
    norm_verticalDomainInverse_sub_le
      (fixedMassOperator_inner_symmetric m strength ε counterterm noise hReal)
      hR (by simp [Complex.mul_re]) hS

/-- A finite collection of quadratic-form tests of the physical resolvent.
The real argument accommodates deterministic centering or a real noise
phase shared by the compared resolvents. -/
def fixedMassResolventPhase {I : Type*} (m : ℝ) (hm : 0 < m) (strength ε counterterm : ℝ)
    (z : ℂ) (g : ℝ) (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2)
    (p : C(UnitTorus, ℂ) × ℝ) : ℂ :=
  Complex.exp ((((g⁻¹ : ℝ) : ℂ) * ∑ i ∈ s, (w i : ℂ) *
    ⟪f i, fixedMassShiftedInverseVersion m hm strength ε counterterm z p.1 (f i)⟫_ℂ) * Complex.I
      + (p.2 : ℂ) * Complex.I)

theorem measurable_fixedMassResolventPhase {I : Type*} (m : ℝ) (hm : 0 < m)
    (strength ε counterterm : ℝ) (z : ℂ) (g : ℝ)
    (s : Finset I) (w : I → ℝ) (f : I → UnitTorusL2) :
    Measurable (fixedMassResolventPhase m hm strength ε counterterm z g s w f) := by
  have hInverse : Measurable (fun p : C(UnitTorus, ℂ) × ℝ =>
      fixedMassShiftedInverseVersion m hm strength ε counterterm z p.1) :=
    (measurable_fixedMassShiftedInverseVersion m hm strength ε counterterm z).comp measurable_fst
  unfold fixedMassResolventPhase
  apply Complex.continuous_exp.measurable.comp
  apply Measurable.add
  · apply Measurable.mul _ measurable_const
    apply Measurable.mul measurable_const
    apply Finset.measurable_sum
    intro i _
    apply Measurable.mul measurable_const
    let probe : UnitTorusOperator →L[ℂ] ℂ :=
      (innerSL ℂ (f i)).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 (f i))
    exact probe.continuous.measurable.comp hInverse
  · exact (Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const

end FixedMass
