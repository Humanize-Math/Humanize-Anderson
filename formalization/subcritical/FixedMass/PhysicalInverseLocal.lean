import FixedMass.PhysicalInverseComplex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Bounded nonnegative imaginary multiplication on the physical operator
domain, and the localized resolvent contraction used in v9, §10.1. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The free operator with a bounded perturbation, on its Fourier domain. -/
def boundedPerturbedDomainOperator (m : ℝ) (V : UnitTorusOperator) :
    UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  bareDomainOperator m + V.toLinearMap.comp (torusFreeDomain 1).subtype

theorem boundedPerturbedDomainOperator_apply (m : ℝ) (V : UnitTorusOperator)
    (u : UnitTorusDomain) :
    boundedPerturbedDomainOperator m V u = bareDomainOperator m u + V (u : UnitTorusL2) :=
  rfl

theorem bareDomainOperator_inner_symmetric (m : ℝ) (u v : UnitTorusDomain) :
    ⟪bareDomainOperator m u,(v : UnitTorusL2)⟫_ℂ =
      ⟪(u : UnitTorusL2),bareDomainOperator m v⟫_ℂ := by
  simp only [bareDomainOperator, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.subtype_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    torusFreeGenerator_symmetric, map_sub, map_one, Complex.conj_ofReal, RCLike.conj_to_real]

private theorem boundedPerturbedDomainOperator_factor_apply (m : ℝ) (hm : 0 < m)
    (V : UnitTorusOperator) (f : UnitTorusL2) :
    (1 + V * bareGreen m hm : UnitTorusOperator) f =
      boundedPerturbedDomainOperator m V
        ⟨bareGreen m hm f,(bareGreen_isDomainInverse m hm).inDomain f⟩ := by
  rw [boundedPerturbedDomainOperator_apply, (bareGreen_isDomainInverse m hm).apply_inverse]
  rfl

/-- The Borel inverse obtained through the compact Fourier factorization. -/
def boundedPerturbedDomainInverse (m : ℝ) (hm : 0 < m) (V : UnitTorusOperator) :
    UnitTorusOperator :=
  bareGreen m hm * Ring.inverse (1 + V * bareGreen m hm)

theorem measurable_boundedPerturbedDomainInverse (m : ℝ) (hm : 0 < m) :
    Measurable (boundedPerturbedDomainInverse m hm) := by
  have hB : Continuous (fun V : UnitTorusOperator => 1 + V * bareGreen m hm) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hMul : Continuous (fun T => bareGreen m hm * T) := continuous_const.mul continuous_id
  exact hMul.measurable.comp (measurable_unitTorusOperator_inverse.comp hB.measurable)

private theorem boundedPerturbedDomainInverse_of_isUnit (m : ℝ) (hm : 0 < m)
    (V : UnitTorusOperator) (h : IsUnit (1 + V * bareGreen m hm)) :
    IsDomainInverse (boundedPerturbedDomainOperator m V) (boundedPerturbedDomainInverse m hm V) := by
  let G := bareGreen m hm
  let B : UnitTorusOperator := 1 + V * G
  let A := boundedPerturbedDomainOperator m V
  have hG := bareGreen_isDomainInverse m hm
  change IsUnit B at h
  change IsDomainInverse A (G * Ring.inverse B)
  refine ⟨fun f => hG.inDomain (Ring.inverse B f), ?_, ?_⟩
  · intro f
    change A ⟨G (Ring.inverse B f), hG.inDomain _⟩ = f
    rw [← boundedPerturbedDomainOperator_factor_apply]
    exact congrArg (fun T : UnitTorusOperator => T f) (Ring.mul_inverse_cancel B h)
  · intro f
    have hFact : B (bareDomainOperator m f) = A f := by
      rw [boundedPerturbedDomainOperator_factor_apply]
      exact congrArg A (Subtype.ext (hG.inverse_apply f))
    rw [← hFact]
    change G ((Ring.inverse B * B) (bareDomainOperator m f)) = ↑f
    rw [Ring.inverse_mul_cancel B h]
    exact hG.inverse_apply f

private theorem boundedPerturbedDomainOperator_factor_injective (m : ℝ) (hm : 0 < m)
    (V : UnitTorusOperator) {σ : ℝ} (hσ : 0 < σ)
    (hBound : ∀ u : UnitTorusDomain,
      σ * ‖(u : UnitTorusL2)‖ ≤ ‖boundedPerturbedDomainOperator m V u‖) :
    Injective (1 + V * bareGreen m hm : UnitTorusOperator) := by
  let G := bareGreen m hm
  let B : UnitTorusOperator := 1 + V * G
  have hG := bareGreen_isDomainInverse m hm
  intro x y heq
  have hz : B (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact heq
  let u : UnitTorusDomain := ⟨G (x - y),hG.inDomain (x - y)⟩
  have h := hBound u
  rw [← boundedPerturbedDomainOperator_factor_apply m hm V (x - y), hz, norm_zero] at h
  have hu : (u : UnitTorusL2) = 0 := by
    by_contra hn
    exact not_lt_of_ge h (mul_pos hσ (norm_pos_iff.mpr hn))
  apply sub_eq_zero.mp
  have hInj := torusFreeResolvent_injective (L := 1) (m : ℂ) (by exact_mod_cast hm)
  exact hInj (show G (x - y) = G 0 from hu.trans G.map_zero.symm)

private theorem imag_boundedPerturbedDomainOperator_damped (m : ℝ) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (u : UnitTorusDomain) :
    (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V - Complex.I • D) u⟫_ℂ).im =
      -(⟪(u : UnitTorusL2),D u⟫_ℂ).re := by
  let x := (u : UnitTorusL2)
  have hb : (⟪x,bareDomainOperator m u⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (bareDomainOperator m u) x).trans
      (bareDomainOperator_inner_symmetric m u u))
  have hv : (⟪x,V x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (V x) x).trans (hV x x))
  change (⟪x,bareDomainOperator m u + (V x - Complex.I • D x)⟫_ℂ).im = _
  simp only [inner_add_right, inner_sub_right, inner_smul_right, Complex.add_im,
    Complex.sub_im, Complex.mul_im, hb, hv, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add, zero_sub]
  rfl

private theorem norm_boundedPerturbedDomainOperator_damped_lower (m : ℝ)
    (V D : UnitTorusOperator) (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    {σ : ℝ} (hD : ∀ x, σ * ‖x‖ ^ 2 ≤ |(⟪x,D x⟫_ℂ).re|)
    (u : UnitTorusDomain) :
    σ * ‖(u : UnitTorusL2)‖ ≤ ‖boundedPerturbedDomainOperator m (V - Complex.I • D) u‖ := by
  let x := (u : UnitTorusL2)
  let Au := boundedPerturbedDomainOperator m (V - Complex.I • D) u
  have hi := imag_boundedPerturbedDomainOperator_damped m V D hV u
  have hh := (Complex.abs_im_le_norm (⟪x,Au⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) x Au)
  change (⟪x,Au⟫_ℂ).im = _ at hi
  rw [hi, abs_neg] at hh
  have hb := (hD x).trans hh
  change σ * ‖x‖ ≤ ‖Au‖
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  simpa only [pow_two, mul_assoc, mul_comm ‖Au‖] using hb

theorem boundedPerturbedDomainInverse_damped_isDomainInverse
    (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hPos : ∀ x, σ * ‖x‖ ^ 2 ≤ (⟪x,D x⟫_ℂ).re) :
    IsDomainInverse (boundedPerturbedDomainOperator m (V - Complex.I • D))
      (boundedPerturbedDomainInverse m hm (V - Complex.I • D)) := by
  have hadj (x y : UnitTorusL2) :
      ⟪(V - Complex.I • D) x,y⟫_ℂ = ⟪x,(V - Complex.I • (-D)) y⟫_ℂ := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_I, inner_neg_right, neg_mul, mul_neg, hV x y, hD x y]
  have hbPos (x : UnitTorusL2) : σ * ‖x‖ ^ 2 ≤ |(⟪x,D x⟫_ℂ).re| :=
    (hPos x).trans (le_abs_self _)
  have hbNeg (x : UnitTorusL2) : σ * ‖x‖ ^ 2 ≤ |(⟪x,(-D) x⟫_ℂ).re| := by
    simpa only [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re, abs_neg] using hbPos x
  apply boundedPerturbedDomainInverse_of_isUnit
  exact isUnit_one_add_compactFactor (bareGreen m hm) _ _ (isCompactOperator_bareGreen m hm)
    (bareGreen_inner_symmetric m hm) hadj
    (boundedPerturbedDomainOperator_factor_injective m hm _ hσ
      (norm_boundedPerturbedDomainOperator_damped_lower m V D hV hbPos))
    (boundedPerturbedDomainOperator_factor_injective m hm _ hσ
      (norm_boundedPerturbedDomainOperator_damped_lower m V (-D) hV hbNeg))

theorem norm_boundedPerturbedDomainInverse_damped_le
    (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ : ℝ} (hσ : 0 < σ) (hPos : ∀ x, σ * ‖x‖ ^ 2 ≤ (⟪x,D x⟫_ℂ).re) :
    ‖boundedPerturbedDomainInverse m hm (V - Complex.I • D)‖ ≤ σ⁻¹ := by
  let R := boundedPerturbedDomainInverse m hm (V - Complex.I • D)
  have hR := boundedPerturbedDomainInverse_damped_isDomainInverse m hm V D hV hD hσ hPos
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le)
  intro f
  have h := norm_boundedPerturbedDomainOperator_damped_lower m V D hV
    (fun x => (hPos x).trans (le_abs_self _)) ⟨R f,hR.inDomain f⟩
  rw [hR.apply_inverse] at h
  exact (le_inv_mul_iff₀ hσ).2 h

/-- Scalar absorption (sigma) plus the local damping (eta D^2).
For the multiplication operator (D=sqrt d), the added potential is exactly
the imaginary multiplication by (-iieta d). -/
def localDamping (σ η : ℝ) (D : UnitTorusOperator) : UnitTorusOperator :=
  (σ : ℂ) • 1 + (η : ℂ) • (D * D)

theorem localDamping_inner_symmetric (σ η : ℝ) (D : UnitTorusOperator)
    (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ) (x y : UnitTorusL2) :
    ⟪localDamping σ η D x,y⟫_ℂ = ⟪x,localDamping σ η D y⟫_ℂ := by
  simp only [localDamping, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, hD]

theorem re_inner_localDamping (σ η : ℝ) (D : UnitTorusOperator)
    (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ) (x : UnitTorusL2) :
    (⟪x,localDamping σ η D x⟫_ℂ).re = σ * ‖x‖ ^ 2 + η * ‖D x‖ ^ 2 := by
  have hSelf (x : UnitTorusL2) : ⟪x,x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x,x⟫_ℂ = RCLike.ofReal (‖x‖ ^ 2)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  simp only [localDamping, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, inner_add_right, inner_smul_right,
    ← hD x (D x), hSelf, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]

private def sqrtContinuousCutoff (d : C(UnitTorus, ℝ)) : C(UnitTorus, ℂ) :=
  ⟨fun x => (Real.sqrt (d x) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp d.continuous)⟩

/-- Square root of a continuous real cutoff, acting by multiplication. -/
def dampingSquareRoot (d : C(UnitTorus, ℝ)) : UnitTorusOperator :=
  torusMultiplication (sqrtContinuousCutoff d)

theorem dampingSquareRoot_coe (d : C(UnitTorus, ℝ)) (u : UnitTorusL2) :
    ⇑(dampingSquareRoot d u) =ᵐ[(volume : Measure UnitTorus)]
      fun x => (Real.sqrt (d x) : ℂ) * u x :=
  torusMultiplication_coe (sqrtContinuousCutoff d) u

theorem dampingSquareRoot_inner_symmetric (d : C(UnitTorus, ℝ)) (x y : UnitTorusL2) :
    ⟪dampingSquareRoot d x,y⟫_ℂ = ⟪x,dampingSquareRoot d y⟫_ℂ :=
  (torusMultiplication_symmetric (sqrtContinuousCutoff d)
    (fun z => Complex.conj_ofReal (Real.sqrt (d z))) x y).symm

theorem torusMultiplication_mul_eq (a b : C(UnitTorus, ℂ)) :
    torusMultiplication a * torusMultiplication b = torusMultiplication (a * b) := by
  ext f : 1
  change torusMultiplication a (torusMultiplication b f) = torusMultiplication (a * b) f
  apply Lp.ext
  filter_upwards [torusMultiplication_coe a (torusMultiplication b f),
    torusMultiplication_coe b f, torusMultiplication_coe (a * b) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ContinuousMap.mul_apply, mul_assoc]

theorem dampingSquareRoot_mul_self (d : C(UnitTorus, ℝ)) (hd : ∀ x, 0 ≤ d x) :
    dampingSquareRoot d * dampingSquareRoot d =
      torusMultiplication ⟨fun x => (d x : ℂ), Complex.continuous_ofReal.comp d.continuous⟩ := by
  let d₂ : C(UnitTorus, ℂ) :=
    ⟨fun x => (d x : ℂ), Complex.continuous_ofReal.comp d.continuous⟩
  change torusMultiplication (sqrtContinuousCutoff d) *
    torusMultiplication (sqrtContinuousCutoff d) = torusMultiplication d₂
  rw [torusMultiplication_mul_eq]
  congr 1
  ext x
  change (Real.sqrt (d x) : ℂ) * (Real.sqrt (d x) : ℂ) = (d x : ℂ)
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd x)]

theorem localDamping_eq_cutoff_multiplication (σ η : ℝ)
    (d : C(UnitTorus, ℝ)) (hd : ∀ x, 0 ≤ d x) :
    localDamping σ η (dampingSquareRoot d) =
      (σ : ℂ) • 1 + (η : ℂ) •
        torusMultiplication ⟨fun x => (d x : ℂ), Complex.continuous_ofReal.comp d.continuous⟩ := by
  rw [localDamping, dampingSquareRoot_mul_self d hd]

/-- Multiplication by the indicator of a measurable set. -/
def restrictedTorusL2 (E : Set UnitTorus) (hE : MeasurableSet E) (f : UnitTorusL2) :
    UnitTorusL2 :=
  ((Lp.memLp f).indicator hE).toLp (E.indicator (f : UnitTorus → ℂ))

set_option maxHeartbeats 600000 in
/-- In the reference solution estimate the weighted mass is bounded by the
ordinary local L² mass on the support of the damping cutoff. -/
theorem norm_dampingSquareRoot_apply_le_indicator (d : C(UnitTorus, ℝ))
    (hd₁ : ∀ x, d x ≤ 1) {E : Set UnitTorus}
    (hE : MeasurableSet E) (hSupp : ∀ x ∉ E, d x = 0) (f : UnitTorusL2) :
    ‖dampingSquareRoot d f‖ ≤ ‖restrictedTorusL2 E hE f‖ := by
  have hRestrict : ⇑(restrictedTorusL2 E hE f) =ᵐ[(volume : Measure UnitTorus)]
      E.indicator (f : UnitTorus → ℂ) := by
    unfold restrictedTorusL2
    exact MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe (sqrtContinuousCutoff d) f, hRestrict] with x hx hxe
  change ‖torusMultiplication (sqrtContinuousCutoff d) f x‖ ≤ ‖restrictedTorusL2 E hE f x‖
  rw [hx, hxe]
  by_cases hxE : x ∈ E
  · rw [Set.indicator_of_mem hxE, norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    change ‖(Real.sqrt (d x) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hd₁ x)
  · rw [Set.indicator_of_not_mem hxE]
    change ‖(Real.sqrt (d x) : ℂ) * f x‖ ≤ ‖(0 : ℂ)‖
    rw [hSupp x hxE, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

theorem isDomainInverse_localDamped (m : ℝ) (hm : 0 < m) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) :
    IsDomainInverse (boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η D))
      (boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η D)) :=
  boundedPerturbedDomainInverse_damped_isDomainInverse m hm V _ hV
    (localDamping_inner_symmetric σ η D hD) hσ fun x => by
      rw [re_inner_localDamping σ η D hD]
      exact le_add_of_nonneg_right (mul_nonneg hη (sq_nonneg _))

theorem localDampedDomainInverse_inner_im (m : ℝ) (hm : 0 < m)
    (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (f : UnitTorusL2) :
    let R := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η D)
    (⟪f,R f⟫_ℂ).im = σ * ‖R f‖ ^ 2 + η * ‖D (R f)‖ ^ 2 := by
  dsimp only
  let R := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η D)
  have hR := isDomainInverse_localDamped m hm V D hV hD hσ hη
  let u : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
  have h := imag_boundedPerturbedDomainOperator_damped m V (localDamping σ η D) hV u
  rw [hR.apply_inverse f] at h
  change (⟪f,R f⟫_ℂ).im = _
  rw [← inner_conj_symm (𝕜 := ℂ) f (R f), Complex.conj_im, h, neg_neg,
    re_inner_localDamping σ η D hD]

/-- The first comparison in v9, §10.1. The source equation for the
weighted difference yields a contraction in the local damping weight. -/
theorem norm_weighted_damped_solution_le
    (D R : UnitTorusOperator) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    (hR : ∀ x, 0 ≤ (⟪x,R x⟫_ℂ).im)
    {η : ℝ} (hη : 0 ≤ η) {u v : UnitTorusL2}
    (hEq : u = v + ((η : ℂ) * Complex.I) • R (D (D u))) :
    ‖D u‖ ≤ ‖D v‖ := by
  let x := D u
  let y := D v
  have hDamp : x - ((η : ℂ) * Complex.I) • D (R (D x)) = y := by
    have h := congrArg D hEq
    rw [map_add, map_smul] at h
    change x = y + ((η : ℂ) * Complex.I) • D (R (D x)) at h
    exact sub_eq_of_eq_add h
  have hRe : (⟪x,y⟫_ℂ).re = ‖x‖ ^ 2 + η * (⟪D x,R (D x)⟫_ℂ).im := by
    rw [← hDamp, inner_sub_right, inner_smul_right, ← hD x (R (D x)), Complex.sub_re, Complex.mul_re]
    have hSelf : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    simp only [hSelf, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_mul, zero_sub, sub_neg_eq_add]
  have hCauchy := (Complex.re_le_norm (⟪x,y⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) x y)
  rw [hRe] at hCauchy
  change ‖x‖ ≤ ‖y‖
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  rw [← pow_two]
  exact (le_add_of_nonneg_right (mul_nonneg hη (hR (D x)))).trans hCauchy

/-- The contraction written for two inverses of operators on the common
physical domain, related by adding (-iieta D^2). -/
theorem norm_weighted_dampedDomainInverse_apply_le
    {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2} {R S : UnitTorusOperator}
    (D : UnitTorusOperator) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {η : ℝ} (hη : 0 ≤ η) (hR : IsDomainInverse A R)
    (hPos : ∀ x, 0 ≤ (⟪x,R x⟫_ℂ).im)
    (hS : IsDomainInverse (A - ((η : ℂ) * Complex.I) •
      (D * D).toLinearMap.comp (torusFreeDomain 1).subtype) S)
    (f : UnitTorusL2) :
    ‖D (S f)‖ ≤ ‖D (R f)‖ := by
  apply norm_weighted_damped_solution_le D R hD hPos hη
  have h := hS.apply_inverse f
  let v : UnitTorusDomain := ⟨S f,hS.inDomain f⟩
  change A v - ((η : ℂ) * Complex.I) • D (D (S f)) = f at h
  have hSource : A v = f + ((η : ℂ) * Complex.I) • D (D (S f)) :=
    eq_add_of_sub_eq h
  have hApply := congrArg R hSource
  rw [hR.inverse_apply v, map_add, map_smul] at hApply
  exact hApply

theorem norm_dampingSquareRoot_localDampedInverse_apply_le
    (m : ℝ) (hm : 0 < m) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (d : C(UnitTorus, ℝ))
    {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (f : UnitTorusL2) :
    let D := dampingSquareRoot d
    let Ry := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η D)
    let R0 := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
    ‖D (Ry f)‖ ≤ ‖D (R0 f)‖ := by
  dsimp only
  let D := dampingSquareRoot d
  let A (a : ℝ) := boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ a D)
  let R (a : ℝ) := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ a D)
  have hD := dampingSquareRoot_inner_symmetric d
  have hR0 : IsDomainInverse (A 0) (R 0) := isDomainInverse_localDamped m hm V D hV hD hσ le_rfl
  have hRy : IsDomainInverse (A η) (R η) := isDomainInverse_localDamped m hm V D hV hD hσ hη
  have hPos (x : UnitTorusL2) : 0 ≤ (⟪x,R 0 x⟫_ℂ).im := by
    have h := localDampedDomainInverse_inner_im m hm V D hV hD hσ (η := 0) le_rfl x
    change (⟪x,R 0 x⟫_ℂ).im = _ at h
    rw [h, zero_mul, add_zero]
    exact mul_nonneg hσ.le (sq_nonneg _)
  have hA : A η = A 0 - ((η : ℂ) * Complex.I) •
      (D * D).toLinearMap.comp (torusFreeDomain 1).subtype := by
    ext u : 1
    simp only [A, boundedPerturbedDomainOperator_apply, localDamping, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply, Complex.ofReal_zero, zero_smul, add_zero, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply]
    module
  have hS : IsDomainInverse (A 0 - ((η : ℂ) * Complex.I) •
      (D * D).toLinearMap.comp (torusFreeDomain 1).subtype) (R η) := hA ▸ hRy
  exact norm_weighted_dampedDomainInverse_apply_le D hD hη hR0 hPos hS f

/-- The two potentials need agree only where the cutoff is nonzero.
The common imaginary potential cancels in the same pointwise identity.
The residual after cutting off the original solution is exactly the
restricted source minus the differential commutator. -/
theorem localizedDomainInverse_residual_eq
    (m : ℝ) (W W' χ : C(UnitTorus, ℂ))
    (hAgree : ∀ x, χ x ≠ 0 → W' x = W x)
    {u v : UnitTorusDomain} (hCut : (v : UnitTorusL2) = torusMultiplication χ (u : UnitTorusL2))
    {f : UnitTorusL2} (hSource : boundedPerturbedDomainOperator m (torusMultiplication W) u = f) :
    f - boundedPerturbedDomainOperator m (torusMultiplication W') v =
      (f - torusMultiplication χ f) -
        (bareDomainOperator m v - torusMultiplication χ (bareDomainOperator m u)) := by
  have hSame : W' * χ = χ * W := by
    ext x
    simp only [ContinuousMap.mul_apply]
    by_cases hχ : χ x = 0
    · rw [hχ, mul_zero, zero_mul]
    rw [hAgree x hχ, mul_comm]
  have hMul : torusMultiplication W' * torusMultiplication χ =
      torusMultiplication χ * torusMultiplication W := by
    rw [torusMultiplication_mul_eq, torusMultiplication_mul_eq, hSame]
  have hEq : torusMultiplication W' (v : UnitTorusL2) =
      torusMultiplication χ (torusMultiplication W (u : UnitTorusL2)) := by
    rw [hCut]
    exact congrArg (fun M : UnitTorusOperator => M (u : UnitTorusL2)) hMul
  rw [boundedPerturbedDomainOperator_apply, hEq, ← hSource,
    boundedPerturbedDomainOperator_apply, map_add]
  abel

/-- Testing the localized residual equation controls the mass of its
solution in the damping region, uniformly in the real potential. -/
theorem damping_mul_norm_sq_le_residual
    (m : ℝ) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ η : ℝ} (hσ : 0 ≤ σ) (u : UnitTorusDomain) :
    η * ‖D (u : UnitTorusL2)‖ ^ 2 ≤
      ‖⟪(u : UnitTorusL2),
        boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η D) u⟫_ℂ‖ := by
  have h := imag_boundedPerturbedDomainOperator_damped m V (localDamping σ η D) hV u
  rw [re_inner_localDamping σ η D hD] at h
  have hAbs := Complex.abs_im_le_norm
    (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m
      (V - Complex.I • localDamping σ η D) u⟫_ℂ)
  rw [h, abs_neg] at hAbs
  exact (le_add_of_nonneg_left (mul_nonneg hσ (sq_nonneg _))).trans ((le_abs_self _).trans hAbs)

/-- Local energy, source duality and the imaginary damping estimate close
the residual bound with explicit dependence on the absorption. -/
theorem localized_energy_bound
    {X N C η P D : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hC : 0 ≤ C) (hη : 0 < η)
    (hPd : η * D ≤ P) (hSource : P ≤ C * N * X)
    (hEnergy : X ^ 2 ≤ C * (P + D)) :
    X ≤ C ^ 2 * (1 + η⁻¹) * N := by
  have hD : D ≤ η⁻¹ * P := (le_inv_mul_iff₀ hη).2 hPd
  have hSq : X ^ 2 ≤ (C ^ 2 * (1 + η⁻¹) * N) * X := calc
    _ ≤ C * (P + D) := hEnergy
    _ ≤ C * (P + η⁻¹ * P) := mul_le_mul_of_nonneg_left (add_le_add_left hD P) hC
    _ = (C * (1 + η⁻¹)) * P := by ring
    _ ≤ (C * (1 + η⁻¹)) * (C * N * X) :=
      mul_le_mul_of_nonneg_left hSource (mul_nonneg hC (by positivity))
    _ = _ := by ring
  by_cases h0 : X = 0
  · rw [h0]
    positivity
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using hSq)
    (lt_of_le_of_ne hX (Ne.symm h0))

/-- The residual remains unchanged by the cutoff test when the cutoff is
one on its support. The localized quadratic identity then reduces to the
residual pairing and the norm of the solution in the damping region. -/
theorem localized_energy_of_cutoff_identity
    (w p : UnitTorusL2) (D ζ : UnitTorusOperator)
    {X C error : ℝ} (hC : 1 ≤ C)
    (hIdentity : X ^ 2 = (⟪ζ (ζ w),p⟫_ℂ).re + error)
    (hSupport : ⟪ζ (ζ w),p⟫_ℂ = ⟪w,p⟫_ℂ)
    (hError : error ≤ C * ‖D w‖ ^ 2) :
    X ^ 2 ≤ C * (‖⟪w,p⟫_ℂ‖ + ‖D w‖ ^ 2) := by
  rw [hIdentity, hSupport, mul_add]
  exact add_le_add ((Complex.re_le_norm _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (norm_nonneg ⟪w,p⟫_ℂ))) hError

/-- Resolvent subtraction after cutting off the original solution.
Here the additive map is complex conjugation on the common Fourier space
when the real part and the damping are real multipliers and the test is real. -/
theorem localizedDomainInverse_pairing_sub
    {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2} {R : UnitTorusOperator}
    (hR : IsDomainInverse A R) (J : UnitTorusL2 →+ UnitTorusL2)
    (f u : UnitTorusL2) (v w : UnitTorusDomain)
    (hJ : R.adjoint f = J (R f)) (hw : (w : UnitTorusL2) = R f - (v : UnitTorusL2)) :
    let p := f - A v
    ⟪f,R f - u⟫_ℂ =
      ⟪f,(v : UnitTorusL2) - u⟫_ℂ + ⟪J (v : UnitTorusL2),p⟫_ℂ +
        ⟪J (w : UnitTorusL2),p⟫_ℂ := by
  dsimp only
  let p := f - A v
  have hRp : R p = (w : UnitTorusL2) := by
    dsimp only [p]
    rw [map_sub, hR.inverse_apply, hw]
  have hSum : (v : UnitTorusL2) + (w : UnitTorusL2) = R f := by
    rw [hw]
    abel
  have hDiff : R f - u = ((v : UnitTorusL2) - u) + (w : UnitTorusL2) := by
    rw [← hSum]
    abel
  have hSplit : R.adjoint f = J (v : UnitTorusL2) + J (w : UnitTorusL2) := by
    rw [hJ, ← hSum, map_add]
  have hPair : ⟪f,(w : UnitTorusL2)⟫_ℂ =
      ⟪J (v : UnitTorusL2),p⟫_ℂ + ⟪J (w : UnitTorusL2),p⟫_ℂ := by
    calc
      _ = ⟪f,R p⟫_ℂ := congrArg (fun q : UnitTorusL2 => ⟪f,q⟫_ℂ) hRp.symm
      _ = ⟪R.adjoint f,p⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left R p f).symm
      _ = _ := by rw [hSplit, inner_add_left]
  change ⟪f,R f - u⟫_ℂ =
    ⟪f,(v : UnitTorusL2) - u⟫_ℂ + ⟪J (v : UnitTorusL2),p⟫_ℂ +
      ⟪J (w : UnitTorusL2),p⟫_ℂ
  rw [hDiff, inner_add_right, hPair, add_assoc]

/-- In the cutoff term of the local comparison one may replace the
source by its restriction to the region where the cutoff differs from one. -/
theorem norm_localized_source_pairing_le
    {f fE u v : UnitTorusL2} {N : ℝ} (hN : 0 ≤ N)
    (hSupport : ⟪f,v - u⟫_ℂ = ⟪fE,v - u⟫_ℂ)
    (hf : ‖fE‖ ≤ N) (hu : ‖v - u‖ ≤ N) :
    ‖⟪f,v - u⟫_ℂ‖ ≤ N ^ 2 := by
  rw [hSupport, pow_two]
  exact (norm_inner_le_norm (𝕜 := ℂ) fE (v - u)).trans
    (mul_le_mul hf hu (norm_nonneg _) hN)

/-- Deterministic local pairing transfer from the actual damped residual
equation. The cutoff and annular dual form estimates enter through the
localized source and energy bounds. -/
theorem norm_localDampedDomainInverse_transfer_le
    (m : ℝ) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ η : ℝ} (hσ : 0 ≤ σ) (hη : 0 < η) (hη₁ : η ≤ 1) {R : UnitTorusOperator}
    (hR : IsDomainInverse
      (boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η D)) R)
    (J : UnitTorusL2 →+ UnitTorusL2) (f u : UnitTorusL2) (v w : UnitTorusDomain)
    (hJ : R.adjoint f = J (R f)) (hw : (w : UnitTorusL2) = R f - (v : UnitTorusL2))
    {X N C : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hCut : ‖⟪f,(v : UnitTorusL2) - u⟫_ℂ‖ ≤ N ^ 2)
    (hLocal :
      let p := f - boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η D) v
      ‖⟪(w : UnitTorusL2),p⟫_ℂ‖ ≤ C * N * X ∧
      ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖ ≤ C * N * X ∧
      ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖ ≤ C * N ^ 2 ∧
      X ^ 2 ≤ C * (‖⟪(w : UnitTorusL2),p⟫_ℂ‖ + ‖D (w : UnitTorusL2)‖ ^ 2)) :
    ‖⟪f,R f - u⟫_ℂ‖ ≤ (1 + C + 2 * C ^ 3) * η⁻¹ * N ^ 2 := by
  let A := boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η D)
  let p := f - A v
  obtain ⟨hParam, hParamJ, hTest, hEnergy⟩ := hLocal
  have hW : A w = p := by
    let w0 : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
    have hW0 : w = w0 - v := Subtype.ext hw
    rw [hW0, map_sub, hR.apply_inverse f]
  have hAbs := damping_mul_norm_sq_le_residual m V D hV hD hσ (η := η) w
  change η * ‖D (w : UnitTorusL2)‖ ^ 2 ≤ ‖⟪(w : UnitTorusL2),A w⟫_ℂ‖ at hAbs
  rw [hW] at hAbs
  have hXBound := localized_energy_bound hX hN hC hη hAbs hParam hEnergy
  have hY : 1 ≤ η⁻¹ := by
    have h := (le_inv_mul_iff₀ hη).2 (show η * 1 ≤ 1 by simpa only [mul_one] using hη₁)
    simpa only [mul_one] using h
  rw [localizedDomainInverse_pairing_sub hR J f u v w hJ hw]
  calc
    _ ≤ (‖⟪f,(v : UnitTorusL2) - u⟫_ℂ‖ + ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖) +
        ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (N ^ 2 + C * N ^ 2) + C * N * X :=
      add_le_add (add_le_add hCut hTest) hParamJ
    _ ≤ (N ^ 2 + C * N ^ 2) + C * N * (C ^ 2 * (1 + η⁻¹) * N) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hXBound (mul_nonneg hC hN)) _
    _ = (1 + C + C ^ 3 * (1 + η⁻¹)) * N ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ ((1 + C) * η⁻¹) + C ^ 3 * (η⁻¹ + η⁻¹) := by
          exact add_le_add (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 1 + C))
            (mul_le_mul_of_nonneg_left (add_le_add_right hY _) (by positivity))
        _ = _ := by ring

/-- The exponential is 1-Lipschitz on the closed left half-plane. -/
theorem norm_cexp_sub_le_of_re_nonpos {a b : ℂ} (ha : a.re ≤ 0) (hb : b.re ≤ 0) :
    ‖Complex.exp a - Complex.exp b‖ ≤ ‖a - b‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Complex.exp) (C := 1) (fun z _ => Complex.differentiable_exp.differentiableAt)
    (fun z (hz : z.re ≤ 0) => by
      rw [Complex.deriv_exp, Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz)
    (convex_halfSpace_re_le 0) hb ha
  simpa only [one_mul] using h

/-- Quadratic-form error controls the corresponding joint exponential
for every finite family in the closed upper half-plane. -/
theorem norm_localResolventPhase_sub_le {J : Type*} (s : Finset J)
    (Q Q' : J → ℂ) {g : ℝ} (hg : 0 < g)
    (hQ : ∀ j ∈ s, 0 ≤ (Q j).im) (hQ' : ∀ j ∈ s, 0 ≤ (Q' j).im) :
    ‖Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, Q' j) * Complex.I) -
        Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, Q j) * Complex.I)‖ ≤
      g⁻¹ * ∑ j ∈ s, ‖Q' j - Q j‖ := by
  let a : ℂ := ((g⁻¹ : ℝ) : ℂ)
  have hRe (z : ℂ) (hz : 0 ≤ z.im) : (a * z * Complex.I).re ≤ 0 := by
    dsimp only [a]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, mul_zero, zero_mul, zero_sub, add_zero]
    exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hg.le) hz)
  have hQsum : 0 ≤ (∑ j ∈ s, Q j).im := by
    rw [Complex.im_sum]
    exact Finset.sum_nonneg hQ
  have hQ'sum : 0 ≤ (∑ j ∈ s, Q' j).im := by
    rw [Complex.im_sum]
    exact Finset.sum_nonneg hQ'
  rw [← Complex.ofReal_inv]
  change ‖Complex.exp (a * (∑ j ∈ s, Q' j) * Complex.I) -
      Complex.exp (a * (∑ j ∈ s, Q j) * Complex.I)‖ ≤ _
  refine (norm_cexp_sub_le_of_re_nonpos (hRe _ hQ'sum) (hRe _ hQsum)).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_I, mul_one, ← Finset.sum_sub_distrib]
  have ha : ‖a‖ = g⁻¹ := by
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
  rw [ha]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hg.le)

private theorem shiftedDomainInverse_quadratic_im
    {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (hSym : ∀ u v : UnitTorusDomain, ⟪A u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),A v⟫_ℂ)
    {S : UnitTorusOperator} {z : ℂ}
    (hS : IsDomainInverse (A - z • (torusFreeDomain 1).subtype) S) (f : UnitTorusL2) :
    (⟪f,S f⟫_ℂ).im = z.im * ‖S f‖ ^ 2 := by
  let u : UnitTorusDomain := ⟨S f,hS.inDomain f⟩
  let x := (u : UnitTorusL2)
  have hIm : (⟪x,A u⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (A u) x).trans (hSym u u))
  have hSource : A u - z • x = f := hS.apply_inverse f
  have hSelf : ⟪x,x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪x,x⟫_ℂ = RCLike.ofReal (‖x‖ ^ 2)
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  change (⟪f,x⟫_ℂ).im = z.im * ‖x‖ ^ 2
  rw [← inner_conj_symm (𝕜 := ℂ) f x, Complex.conj_im, ← hSource, inner_sub_right,
    inner_smul_right, hSelf, Complex.sub_im, hIm, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, zero_sub, neg_neg]

/-- Quantitative comparison of the real and imaginary finite-probe
phases for a symmetric operator with a genuine real inverse. -/
theorem norm_verticalDomainInverse_phase_sub_le {J : Type*} (s : Finset J) (f : J → UnitTorusL2)
    {A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2}
    (hSym : ∀ u v : UnitTorusDomain, ⟪A u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),A v⟫_ℂ)
    {R S : UnitTorusOperator} (hR : IsDomainInverse A R) {σ g : ℝ} (hσ : 0 ≤ σ) (hg : 0 < g)
    (hS : IsDomainInverse (A - ((σ : ℂ) * Complex.I) • (torusFreeDomain 1).subtype) S) :
    ‖Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, ⟪f j,S (f j)⟫_ℂ) * Complex.I) -
        Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, ⟪f j,R (f j)⟫_ℂ) * Complex.I)‖ ≤
      g⁻¹ * (σ * ‖R‖ ^ 2) * ∑ j ∈ s, ‖f j‖ ^ 2 := by
  have hR0 : IsDomainInverse (A - (0 : ℂ) • (torusFreeDomain 1).subtype) R := by
    simpa only [zero_smul, sub_zero] using hR
  have hNorm : ‖S - R‖ ≤ σ * ‖R‖ ^ 2 := by
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hσ] using
      norm_verticalDomainInverse_sub_le hSym hR (by simp [Complex.mul_re]) hS
  refine (norm_localResolventPhase_sub_le s (fun j => ⟪f j,R (f j)⟫_ℂ)
    (fun j => ⟪f j,S (f j)⟫_ℂ) hg ?_ ?_).trans ?_
  · intro j _
    rw [shiftedDomainInverse_quadratic_im hSym hR0, Complex.zero_im, zero_mul]
  · intro j _
    rw [shiftedDomainInverse_quadratic_im hSym hS, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    exact mul_nonneg hσ (sq_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hg.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← inner_sub_right]
  change ‖⟪f j,(S - R) (f j)⟫_ℂ‖ ≤ _
  calc
    _ ≤ ‖f j‖ * ‖(S - R) (f j)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖f j‖ * (‖S - R‖ * ‖f j‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖f j‖ * (σ * ‖R‖ ^ 2 * ‖f j‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end FixedMass
