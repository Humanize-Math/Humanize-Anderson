import FixedMass.PhysicalInverseLocalScale

/-! Form control of the localized reference solution in v9, §10.1. -/

open Function MeasureTheory PAM4D Submodule
open scoped ComplexConjugate ContDiff ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem norm_smoothCutoff_apply_le (ζ : C(UnitTorus, ℂ)) (hζ₁ : ∀ x, ‖ζ x‖ ≤ 1) (u : UnitTorusL2) :
    ‖torusMultiplication ζ u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe ζ u] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hζ₁ x)

private theorem norm_inner_localized_source_le (ζ : C(UnitTorus, ℂ)) (hζ₁ : ∀ x, ‖ζ x‖ ≤ 1)
    {E : Set UnitTorus} (hE : MeasurableSet E) (hSupp : ∀ x ∉ E, ζ x = 0) (f u : UnitTorusL2) :
    ‖⟪torusMultiplication ζ (torusMultiplication ζ u),f⟫_ℂ‖ ≤
      ‖torusMultiplication ζ u‖ * ‖restrictedTorusL2 E hE f‖ := by
  let w := torusMultiplication ζ (torusMultiplication ζ u)
  let fE := restrictedTorusL2 E hE f
  have hw (x : UnitTorus) (h : x ∉ E) : ζ x = 0 := hSupp x h
  have hfE : ⇑fE =ᵐ[(volume : Measure UnitTorus)] E.indicator (f : UnitTorus → ℂ) := by
    unfold fE restrictedTorusL2
    exact MemLp.coeFn_toLp _
  have hPair : ⟪w,f⟫_ℂ = ⟪w,fE⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [torusMultiplication_coe ζ (torusMultiplication ζ u), hfE] with x hx hxe
    by_cases h : x ∈ E
    · rw [hxe, Set.indicator_of_mem h]
    · change w x = _ at hx
      rw [hx, hw x h, zero_mul, RCLike.inner_apply', RCLike.inner_apply', map_zero, zero_mul, zero_mul]
  change ‖⟪w,f⟫_ℂ‖ ≤ _
  rw [hPair]
  exact (norm_inner_le_norm (𝕜 := ℂ) w fE).trans
    (mul_le_mul_of_nonneg_right (norm_smoothCutoff_apply_le ζ hζ₁ (torusMultiplication ζ u)) (norm_nonneg _))

/-- Local form energy of a damped solution with arbitrary source. The
source is restricted to the support of the testing cutoff. -/
theorem scaled_physical_localized_reference_form_le
    (m : ℝ) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (ζ : C(UnitTorus, ℂ)) (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (ζ x) = ζ x)
    (hComm : ∀ x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (d : C(UnitTorus, ℝ)) (σ η : ℝ) {r L K : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      r ^ 2 * (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re)
    (hWeight : ∀ x, ‖ζ x‖ ≤ Real.sqrt (d x)) (hζ₁ : ∀ x, ‖ζ x‖ ≤ 1)
    (hDerivative : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ (K / r) * Real.sqrt (d x))
    {E : Set UnitTorus} (hE : MeasurableSet E) (hSupp : ∀ x ∉ E, ζ x = 0)
    (u : UnitTorusDomain) (f : UnitTorusL2)
    (hSource : boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η (dampingSquareRoot d)) u = f) :
    let A := boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1)
    r * shiftedFormNorm A (unitDomainCutoff ζ hζ u) ≤
      Real.sqrt (1 + L + 4 * K ^ 2) *
        (‖dampingSquareRoot d (u : UnitTorusL2)‖ + r ^ 2 * ‖restrictedTorusL2 E hE f‖) := by
  dsimp only
  let α := L / r ^ 2
  let W : UnitTorusOperator := V + (α : ℂ) • 1
  let A := boundedPerturbedDomainOperator m W
  let M := torusMultiplication ζ
  let Q := localDamping σ η (dampingSquareRoot d)
  let e := unitDomainCutoff ζ hζ
  let x := (u : UnitTorusL2)
  let a := ‖dampingSquareRoot d x‖
  let b := r ^ 2 * ‖restrictedTorusL2 E hE f‖
  have hWSym (x y : UnitTorusL2) : ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ := by
    simp only [W, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hV]
  have hASym (x y : UnitTorusDomain) :
      ⟪A x,(y : UnitTorusL2)⟫_ℂ = ⟪(x : UnitTorusL2),A y⟫_ℂ := by
    simp only [A, boundedPerturbedDomainOperator_apply, inner_add_left, inner_add_right,
      bareDomainOperator_inner_symmetric, hWSym]
  have hMSym (x y : UnitTorusL2) : ⟪M x,y⟫_ℂ = ⟪x,M y⟫_ℂ :=
    (torusMultiplication_symmetric ζ hReal x y).symm
  have hAW (x : UnitTorusL2) : W (M x) = M (W x) := by
    simp only [W, M, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hComm]
  have hEquation : A u = f + (α : ℂ) • x + Complex.I • Q x := by
    rw [← hSource]
    simp only [A, W, Q, x, boundedPerturbedDomainOperator_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    abel
  have hDamp : ⟪M (M x),Q x⟫_ℂ = ⟪M x,Q (M x)⟫_ℂ := by
    rw [hMSym, ← localDamping_commutes_torusMultiplication σ η d ζ x]
  have hQSym := localDamping_inner_symmetric σ η (dampingSquareRoot d) (dampingSquareRoot_inner_symmetric d)
  have hIm : (⟪M x,Q (M x)⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (Q (M x)) (M x)).trans (hQSym _ _))
  have hRe : (⟪M (M x),A u⟫_ℂ).re = (⟪M (M x),f⟫_ℂ).re + α * ‖M x‖ ^ 2 := by
    have hShift : ⟪M (M x),x⟫_ℂ = ⟪M x,M x⟫_ℂ := hMSym _ _
    have hSelf : (⟪M x,M x⟫_ℂ).re = ‖M x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hEquation]
    simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      hShift, hDamp, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      hIm, mul_zero, zero_mul, sub_zero, add_zero, hSelf]
  have hQ : 0 ≤ (⟪(e u : UnitTorusL2),A (e u)⟫_ℂ).re :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hPos (e u))) (pow_pos hr 2)
  have hForm : shiftedFormNorm A (e u) ^ 2 ≤
      a * ‖restrictedTorusL2 E hE f‖ + (α + 4 * (K / r) ^ 2) * a ^ 2 := by
    rw [shiftedFormNorm, Real.sq_sqrt hQ,
      re_shiftedForm_double_commutator A hASym M hMSym e (unitDomainCutoff_coe ζ hζ) u]
    change (⟪M (M x),A u⟫_ℂ).re - _ ≤ _
    rw [hRe, show A (e (e u)) - (M (A (e u)) + M (A (e u))) + M (M (A u)) =
      bareDomainOperator m (e (e u)) -
        (M (bareDomainOperator m (e u)) + M (bareDomainOperator m (e u))) +
          M (M (bareDomainOperator m u)) from
      boundedPerturbedDomainOperator_cutoff_double_commutator m W ζ hζ hAW u]
    have hErr := bareDomainOperator_cutoff_double_commutator_error_le m ζ hζ hReal d
      (div_nonneg hK hr.le) hDerivative u
    have hNorm : ‖M x‖ ≤ a := norm_torusMultiplication_apply_le_dampingSquareRoot ζ d hWeight x
    have hPair := (Complex.re_le_norm (⟪M (M x),f⟫_ℂ)).trans
      ((norm_inner_localized_source_le ζ hζ₁ hE hSupp f x).trans
        (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)))
    have hMain := add_le_add (add_le_add hPair (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (div_nonneg hL (sq_nonneg r)))) hErr
    change _ ≤ a * ‖restrictedTorusL2 E hE f‖ + α * a ^ 2 + (4 * (K / r) ^ 2) * a ^ 2 at hMain
    rw [sub_eq_add_neg, ← neg_div, add_mul]
    simpa only [add_assoc] using hMain
  have hScaled :
      (r * shiftedFormNorm A (e u)) ^ 2 ≤ a * b + (L + 4 * K ^ 2) * a ^ 2 := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hForm (sq_nonneg r)).trans_eq
    dsimp only [α, b]
    field_simp [hr.ne']
    ring
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg r) (norm_nonneg _)
  have hS : 0 ≤ L + 4 * K ^ 2 := by positivity
  have hS₁ := mul_nonneg hS (sq_nonneg b)
  have hS₂ := mul_nonneg hS (mul_nonneg ha hb)
  have hFinal :
      (r * shiftedFormNorm A (e u)) ^ 2 ≤ (1 + L + 4 * K ^ 2) * (a + b) ^ 2 :=
    hScaled.trans (by nlinarith only [sq_nonneg (a - b), mul_nonneg ha hb, hS₁, hS₂])
  change r * shiftedFormNorm A (e u) ≤ Real.sqrt (1 + L + 4 * K ^ 2) * (a + b)
  rw [← Real.sqrt_sq (add_nonneg ha hb), ← Real.sqrt_mul (by positivity : 0 ≤ 1 + L + 4 * K ^ 2)]
  exact Real.le_sqrt_of_sq_le hFinal

/-- When two multiplication potentials agree under a cutoff, so do their
localized shifted form norms. -/
theorem shiftedFormNorm_eq_of_cutoff_potentials_agree (m : ℝ)
    (V V' : UnitTorusOperator) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hAgree : ∀ x, V (torusMultiplication χ x) = V' (torusMultiplication χ x))
    (u : UnitTorusDomain) :
    shiftedFormNorm (boundedPerturbedDomainOperator m V) (unitDomainCutoff χ hχ u) =
      shiftedFormNorm (boundedPerturbedDomainOperator m V') (unitDomainCutoff χ hχ u) := by
  simp only [shiftedFormNorm, boundedPerturbedDomainOperator_apply, unitDomainCutoff_coe, hAgree]

theorem unitDomainCutoff_commutes (χ ζ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    unitDomainCutoff χ hχ (unitDomainCutoff ζ hζ u) =
      unitDomainCutoff ζ hζ (unitDomainCutoff χ hχ u) := by
  have hM : torusMultiplication χ * torusMultiplication ζ =
      torusMultiplication ζ * torusMultiplication χ := by
    rw [torusMultiplication_mul_eq, torusMultiplication_mul_eq, mul_comm χ ζ]
  apply Subtype.ext
  simp only [unitDomainCutoff_coe]
  exact congrArg (fun T : UnitTorusOperator => T (u : UnitTorusL2)) hM

theorem unitTorusL2Conjugation_inner (u v : UnitTorusL2) :
    ⟪unitTorusL2Conjugation u,unitTorusL2Conjugation v⟫_ℂ = conj ⟪u,v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [unitTorusL2Conjugation_coe u, unitTorusL2Conjugation_coe v] with x hx hy
  rw [hx, hy, RCLike.inner_apply', RCLike.inner_apply', map_mul, Complex.conj_conj]

/-- Real cutoffs and real multiplication preserve the norm of the
conjugated residual in the coercive form. -/
theorem shiftedFormNorm_cutoff_conjugation_eq (m : ℝ) (hm : 0 < m)
    (V : UnitTorusOperator) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x)
    (hV : ∀ x, unitTorusL2Conjugation (V x) = V (unitTorusL2Conjugation x))
    (u : UnitTorusDomain) :
    let A := boundedPerturbedDomainOperator m V
    shiftedFormNorm A (unitDomainCutoff χ hχ (unitTorusDomainConjugation u)) =
      shiftedFormNorm A (unitDomainCutoff χ hχ u) := by
  let e := unitDomainCutoff χ hχ
  have he : e (unitTorusDomainConjugation u) = unitTorusDomainConjugation (e u) := by
    apply Subtype.ext
    change (e (unitTorusDomainConjugation u) : UnitTorusL2) =
      unitTorusL2Conjugation (e u : UnitTorusL2)
    simp only [e, unitDomainCutoff_coe]
    exact (unitTorusL2Conjugation_torusMultiplication χ hReal (u : UnitTorusL2)).symm
  have hComm (w : UnitTorusDomain) :
      boundedPerturbedDomainOperator m V (unitTorusDomainConjugation w) =
        unitTorusL2Conjugation (boundedPerturbedDomainOperator m V w) := by
    rw [boundedPerturbedDomainOperator_apply, boundedPerturbedDomainOperator_apply,
      bareDomainOperator_conjugation_commutes m hm, map_add, hV]
    rfl
  change shiftedFormNorm _ (e (unitTorusDomainConjugation u)) = shiftedFormNorm _ (e u)
  rw [he, shiftedFormNorm, shiftedFormNorm, hComm]
  change Real.sqrt (⟪unitTorusL2Conjugation (e u : UnitTorusL2),
      unitTorusL2Conjugation (boundedPerturbedDomainOperator m V (e u))⟫_ℂ).re = _
  rw [unitTorusL2Conjugation_inner, Complex.conj_re]

end FixedMass
