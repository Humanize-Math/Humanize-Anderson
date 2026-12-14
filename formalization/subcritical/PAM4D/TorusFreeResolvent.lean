import PAM4D.TorusFourierBasis
import PAM4D.HeatFourier

/-!
# Physical torus free resolvent on `L²`

The massive Green operator is the bounded Fourier multiplier with
symbol `(m + |k|²)⁻¹` in the physical Haar Hilbert basis.
-/

open Filter Function MeasureTheory Set Submodule
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

private theorem memℓp_mul_bounded {I : Type*} (a : I → ℂ) {C : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ C) (f : ℓ²(I, ℂ)) : Memℓp (fun i ↦ a i * f i) 2 := by
  apply memℓp_gen
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h ⊢
  apply Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (h.mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)

private def lpMulBoundedLinear {I : Type*} (a : I → ℂ) {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) :
    ℓ²(I, ℂ) →ₗ[ℂ] ℓ²(I, ℂ) where
  toFun f := ⟨fun i ↦ a i * f i, memℓp_mul_bounded a ha f⟩
  map_add' := by intro f g; ext i; simp [mul_add]
  map_smul' := by intro c f; ext i; simp [mul_left_comm]

private theorem lpMulBoundedLinear_bound {I : Type*} (a : I → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (f : ℓ²(I, ℂ)) : ‖lpMulBoundedLinear a ha f‖ ≤ C * ‖f‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (mul_nonneg hC (norm_nonneg _))
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hg := (lp.memℓp (lpMulBoundedLinear a ha f)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hf : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h hg ⊢
  rw [mul_pow, hf, ← tsum_mul_left]
  refine hg.tsum_le_tsum (fun i ↦ ?_) (h.mul_left _)
  change ‖a i * f i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)

private def lpMulBounded {I : Type*} (a : I → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    ℓ²(I, ℂ) →L[ℂ] ℓ²(I, ℂ) := (lpMulBoundedLinear a ha).mkContinuous C (lpMulBoundedLinear_bound a hC ha)

private theorem lpMulBounded_apply {I : Type*} (a : I → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C)
    (f : ℓ²(I, ℂ)) (i : I) : lpMulBounded a hC ha f i = a i * f i := rfl

private theorem lpMulBounded_norm_le {I : Type*} (a : I → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    ‖lpMulBounded a hC ha‖ ≤ C := by
  exact LinearMap.mkContinuous_norm_le (lpMulBoundedLinear a ha) hC (lpMulBoundedLinear_bound a hC ha)

variable {L : ℝ} [Fact (0 < L)]

/-- Bounded multiplier in the physical Fourier basis. -/
def torusFourierMultiplier (a : Grid 4 → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  let e := (torusOperatorFourierBasis L).repr.toContinuousLinearEquiv
  e.symm.toContinuousLinearMap.comp ((lpMulBounded a hC ha).comp e.toContinuousLinearMap)

theorem torusFourierMultiplier_repr (a : Grid 4 → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C)
    (f : PhysicalTorusL2 L) (i : Grid 4) :
    (torusOperatorFourierBasis L).repr (torusFourierMultiplier a hC ha f) i =
      a i * (torusOperatorFourierBasis L).repr f i := by
  let e := (torusOperatorFourierBasis L).repr
  change e (e.symm (lpMulBounded a hC ha (e f))) i = _
  rw [e.apply_symm_apply, lpMulBounded_apply]

theorem torusFourierMultiplier_norm_le (a : Grid 4 → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) :
    ‖torusFourierMultiplier (L := L) a hC ha‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
  let e := (torusOperatorFourierBasis L).repr
  change ‖e.symm (lpMulBounded a hC ha (e f))‖ ≤ C * ‖f‖
  rw [e.symm.norm_map, ← e.norm_map f]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (lpMulBounded_norm_le a hC ha) (norm_nonneg _))

/-- A bounded operator with a diagonal Fourier matrix is controlled by one
uniform bound on its diagonal entries. -/
theorem torusOperator_norm_le_of_diagonal (J : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L) {B : ℝ}
    (hB : 0 ≤ B) (hDiag : ∀ k, ‖torusOperatorKernelCoeff J k k‖ ≤ B)
    (hOff : ∀ k l, k ≠ l → torusOperatorKernelCoeff J k l = 0) : ‖J‖ ≤ B := by
  let a (k : Grid 4) := torusOperatorKernelCoeff J k k
  let A := torusFourierMultiplier (L := L) a hB hDiag
  have he : J = A := by
    have hd : Dense (span ℂ (range (torusOperatorMode L)) : Set (PhysicalTorusL2 L)) := by
      rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, torusOperatorMode_span_dense]
      rfl
    apply ContinuousLinearMap.ext_on hd
    rintro f ⟨l, rfl⟩
    let e := torusOperatorFourierBasis L
    apply e.repr.injective
    ext k
    have hRep : e.repr (torusOperatorMode L l) k = if k = l then 1 else 0 := by
      classical
      rw [← torusOperatorFourierBasis_apply, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
    change e.repr (J (torusOperatorMode L l)) k = e.repr (torusFourierMultiplier a hB hDiag (torusOperatorMode L l)) k
    rw [show e = torusOperatorFourierBasis L from rfl, torusFourierMultiplier_repr, hRep,
      HilbertBasis.repr_apply_apply, torusOperatorFourierBasis_apply]
    change torusOperatorKernelCoeff J k l = _
    by_cases h : k = l
    · subst k; simp [a]
    · simp [h, hOff _ _ h]
  rw [he]
  exact torusFourierMultiplier_norm_le a hB hDiag

/-- Symbol of the massive physical Green operator. -/
def torusFreeResolventSymbol (L : ℝ) (m : ℂ) (k : Grid 4) : ℂ :=
  (m + (squareSum (periodicFrequency L k) : ℂ))⁻¹

omit [Fact (0 < L)] in
theorem torusFreeResolventSymbol_norm_le (m : ℂ) (hm : 0 < m.re) (k : Grid 4) :
    ‖torusFreeResolventSymbol L m k‖ ≤ (m.re)⁻¹ := by
  have hSq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : m.re ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simpa only [Complex.add_re, Complex.ofReal_re, le_add_iff_nonneg_right] using hSq
  rw [torusFreeResolventSymbol, norm_inv]
  exact inv_anti₀ hm h

def torusFreeResolvent (m : ℂ) (hm : 0 < m.re) : PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L :=
  torusFourierMultiplier (torusFreeResolventSymbol L m) (inv_nonneg.mpr hm.le)
    (torusFreeResolventSymbol_norm_le m hm)

theorem torusFreeResolvent_norm_le (m : ℂ) (hm : 0 < m.re) :
    ‖torusFreeResolvent (L := L) m hm‖ ≤ (m.re)⁻¹ := torusFourierMultiplier_norm_le _ _ _

theorem torusFreeResolvent_repr (m : ℂ) (hm : 0 < m.re) (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (torusFreeResolvent m hm f) k =
      torusFreeResolventSymbol L m k * (torusOperatorFourierBasis L).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem torusFreeResolvent_injective (m : ℂ) (hm : 0 < m.re) : Injective (torusFreeResolvent (L := L) m hm) := by
  intro f g hfg
  let e := (torusOperatorFourierBasis L).repr
  apply e.injective
  ext k
  have he := congrArg (fun x ↦ e x k) hfg
  change (torusOperatorFourierBasis L).repr (torusFreeResolvent m hm f) k =
    (torusOperatorFourierBasis L).repr (torusFreeResolvent m hm g) k at he
  rw [torusFreeResolvent_repr, torusFreeResolvent_repr] at he
  refine mul_left_cancel₀ (inv_ne_zero ?_) he
  intro hzero
  have hSq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hz
  linarith

omit [Fact (0 < L)] in
private theorem torusFreeDenominator_ne_zero (m : ℂ) (hm : 0 < m.re) (k : Grid 4) :
    m + (squareSum (periodicFrequency L k) : ℂ) ≠ 0 := by
  intro hzero
  have hSq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hz := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hz
  linarith

private theorem massOne_re_pos : 0 < (1 : ℂ).re := by simp

/-- The common domain of the free torus generators is the range of the
mass-one Green operator. -/
def torusFreeDomain (L : ℝ) [Fact (0 < L)] : Submodule ℂ (PhysicalTorusL2 L) :=
  LinearMap.range (torusFreeResolvent 1 massOne_re_pos).toLinearMap

private def torusFreeDomainEquiv (L : ℝ) [Fact (0 < L)] : PhysicalTorusL2 L ≃ₗ[ℂ] torusFreeDomain L :=
  LinearEquiv.ofInjective (torusFreeResolvent 1 massOne_re_pos).toLinearMap
    (torusFreeResolvent_injective 1 massOne_re_pos)

/-- The mass-one free generator `1 - Δ` on its Fourier domain. -/
def torusFreeGenerator (L : ℝ) [Fact (0 < L)] : torusFreeDomain L →ₗ[ℂ] PhysicalTorusL2 L :=
  (torusFreeDomainEquiv L).symm.toLinearMap

@[simp] theorem torusFreeGenerator_massOne_resolvent (f : PhysicalTorusL2 L) :
    torusFreeGenerator L (torusFreeDomainEquiv L f) = f := (torusFreeDomainEquiv L).symm_apply_apply f

private theorem torusFreeResolvent_mass_equation (m : ℂ) (hm : 0 < m.re) (f : PhysicalTorusL2 L) :
    torusFreeResolvent 1 massOne_re_pos (f - (m - 1) • torusFreeResolvent m hm f) =
      torusFreeResolvent m hm f := by
  let e := (torusOperatorFourierBasis L).repr
  apply e.injective
  ext k
  change e (torusFreeResolvent 1 massOne_re_pos (f - (m - 1) • torusFreeResolvent m hm f)) k =
    e (torusFreeResolvent m hm f) k
  simp only [e, torusFreeResolvent_repr, map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torusFreeResolventSymbol]
  field_simp [torusFreeDenominator_ne_zero (L := L) 1 massOne_re_pos k,
    torusFreeDenominator_ne_zero (L := L) m hm k]
  ring

theorem torusFreeResolvent_in_domain (m : ℂ) (hm : 0 < m.re) (f : PhysicalTorusL2 L) :
    torusFreeResolvent m hm f ∈ torusFreeDomain L :=
  ⟨f - (m - 1) • torusFreeResolvent m hm f, torusFreeResolvent_mass_equation m hm f⟩

/-- The genuine Green map into the common free domain. -/
def torusFreeResolventDomain (m : ℂ) (hm : 0 < m.re) : PhysicalTorusL2 L →ₗ[ℂ] torusFreeDomain L :=
  (torusFreeResolvent m hm).toLinearMap.codRestrict _ (torusFreeResolvent_in_domain m hm)

@[simp] theorem torusFreeResolventDomain_coe (m : ℂ) (hm : 0 < m.re) (f : PhysicalTorusL2 L) :
    (torusFreeResolventDomain m hm f : PhysicalTorusL2 L) = torusFreeResolvent m hm f := rfl

/-- Exact inverse identity for the shifted mass on the same operator domain. -/
theorem torusFreeGenerator_resolvent (m : ℂ) (hm : 0 < m.re) (f : PhysicalTorusL2 L) :
    torusFreeGenerator L (torusFreeResolventDomain m hm f) + (m - 1) • torusFreeResolvent m hm f = f := by
  have h : torusFreeDomainEquiv L (f - (m - 1) • torusFreeResolvent m hm f) =
      torusFreeResolventDomain m hm f := by
    apply Subtype.ext
    exact torusFreeResolvent_mass_equation m hm f
  rw [← h, torusFreeGenerator_massOne_resolvent, sub_add_cancel]

theorem torusFreeGenerator_repr (f : torusFreeDomain L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (torusFreeGenerator L f) k =
      (1 + (squareSum (periodicFrequency L k) : ℂ)) * (torusOperatorFourierBasis L).repr (f : PhysicalTorusL2 L) k := by
  have hf : torusFreeResolvent 1 massOne_re_pos (torusFreeGenerator L f) = (f : PhysicalTorusL2 L) := by
    exact congrArg Subtype.val ((torusFreeDomainEquiv L).apply_symm_apply f)
  rw [← hf, torusFreeResolvent_repr, torusFreeResolventSymbol, ← mul_assoc,
    mul_inv_cancel₀ (torusFreeDenominator_ne_zero (L := L) 1 massOne_re_pos k), one_mul]

private theorem torusFreeGenerator_fourier_pair (f g : torusFreeDomain L) (k : Grid 4) :
    ⟪(torusOperatorFourierBasis L).repr (f : PhysicalTorusL2 L) k,
      (torusOperatorFourierBasis L).repr (torusFreeGenerator L g) k⟫_ℂ =
      (1 + (squareSum (periodicFrequency L k) : ℂ)) *
        ⟪(torusOperatorFourierBasis L).repr (f : PhysicalTorusL2 L) k,
          (torusOperatorFourierBasis L).repr (g : PhysicalTorusL2 L) k⟫_ℂ := by
  rw [torusFreeGenerator_repr]
  exact inner_smul_right _ _ _

theorem torusFreeGenerator_symmetric (f g : torusFreeDomain L) :
    ⟪(f : PhysicalTorusL2 L), torusFreeGenerator L g⟫_ℂ =
      ⟪torusFreeGenerator L f, (g : PhysicalTorusL2 L)⟫_ℂ := by
  let e := (torusOperatorFourierBasis L).repr
  rw [← e.inner_map_map, ← e.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr with k
  rw [show e = (torusOperatorFourierBasis L).repr from rfl, torusFreeGenerator_fourier_pair, torusFreeGenerator_repr]
  change _ = ⟪(1 + (squareSum (periodicFrequency L k) : ℂ)) • (torusOperatorFourierBasis L).repr (f : PhysicalTorusL2 L) k,
    (torusOperatorFourierBasis L).repr (g : PhysicalTorusL2 L) k⟫_ℂ
  rw [inner_smul_left, map_add, map_one, Complex.conj_ofReal]

set_option maxHeartbeats 600000 in
theorem torusFreeGenerator_re_ge_norm_sq (f : torusFreeDomain L) :
    ‖(f : PhysicalTorusL2 L)‖ ^ 2 ≤ (⟪(f : PhysicalTorusL2 L), torusFreeGenerator L f⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis L).repr
  let x := e (f : PhysicalTorusL2 L)
  let y := e (torusFreeGenerator L f)
  have hxy : ⟪(f : PhysicalTorusL2 L), torusFreeGenerator L f⟫_ℂ = ⟪x, y⟫_ℂ :=
    (e.inner_map_map _ _).symm
  have hxx : ‖(f : PhysicalTorusL2 L)‖ ^ 2 = (⟪x, x⟫_ℂ).re := by
    exact (congrArg (fun r : ℝ ↦ r ^ 2) (e.norm_map (f : PhysicalTorusL2 L)).symm).trans
      (norm_sq_eq_re_inner (𝕜 := ℂ) x)
  rw [hxy, hxx, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hr (a b : ℓ²(Grid 4, ℂ)) : (∑' k : Grid 4, ⟪a k, b k⟫_ℂ).re = ∑' k, (⟪a k, b k⟫_ℂ).re :=
    Complex.reCLM.map_tsum (lp.summable_inner a b)
  rw [hr x x, hr x y]
  have hs₁ : Summable (fun k : Grid 4 ↦ (⟪x k, x k⟫_ℂ).re) :=
    Complex.reCLM.summable (lp.summable_inner x x)
  have hs₂ : Summable (fun k : Grid 4 ↦ (⟪x k, y k⟫_ℂ).re) :=
    Complex.reCLM.summable (lp.summable_inner x y)
  refine hs₁.tsum_le_tsum (fun k ↦ ?_) hs₂
  change (⟪x k, x k⟫_ℂ).re ≤
    (⟪(torusOperatorFourierBasis L).repr (f : PhysicalTorusL2 L) k,
      (torusOperatorFourierBasis L).repr (torusFreeGenerator L f) k⟫_ℂ).re
  rw [torusFreeGenerator_fourier_pair]
  change _ ≤ ((1 + (squareSum (periodicFrequency L k) : ℂ)) * ⟪x k, x k⟫_ℂ).re
  have hCast : ⟪x k, x k⟫_ℂ = ((‖x k‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x k)).trans (Complex.ofReal_pow _ _).symm
  rw [hCast]
  have hSq : 0 ≤ squareSum (periodicFrequency L k) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right hSq)

/-- Resolvent identity at any two masses in the right half-plane. -/
theorem torusFreeResolvent_sub (m n : ℂ) (hm : 0 < m.re) (hn : 0 < n.re) :
    torusFreeResolvent (L := L) m hm - torusFreeResolvent n hn =
      (n - m) • (torusFreeResolvent m hm * torusFreeResolvent n hn) := by
  ext f : 1
  let e := (torusOperatorFourierBasis L).repr
  apply e.injective
  ext k
  simp only [e, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
    map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    torusFreeResolvent_repr, torusFreeResolventSymbol]
  field_simp [torusFreeDenominator_ne_zero (L := L) m hm k, torusFreeDenominator_ne_zero (L := L) n hn k]
  ring

theorem torusFreeResolvent_sub_norm_le (m n : ℂ) (hm : 0 < m.re) (hn : 0 < n.re) :
    ‖torusFreeResolvent (L := L) m hm - torusFreeResolvent n hn‖ ≤ ‖m - n‖ * (m.re)⁻¹ * (n.re)⁻¹ := by
  rw [torusFreeResolvent_sub, norm_sub_rev m n, mul_assoc]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul (torusFreeResolvent_norm_le m hm) (torusFreeResolvent_norm_le n hn)
    (norm_nonneg _) (inv_nonneg.mpr hm.le))

end PAM4D
