import FixedMass.PhysicalInverseLocalEnergy

/-! The scale factors in the local resolvent comparison of v9, §10.1. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Local observable used in the paper before polarization. -/
def localResolventEnergy (E : Set UnitTorus) (hE : MeasurableSet E)
    (r : ℝ) (R₀ : UnitTorusOperator) (f : UnitTorusL2) : ℝ :=
  ‖restrictedTorusL2 E hE (R₀ f)‖ ^ 2 + r ^ 4 * ‖restrictedTorusL2 E hE f‖ ^ 2

set_option maxHeartbeats 600000 in
/-- The amplitude in the localized energy estimate is bounded using the
solution at zero additional damping. -/
theorem local_damped_amplitude_sq_le
    (m : ℝ) (hm : 0 < m) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (d : C(UnitTorus, ℝ))
    (hd₁ : ∀ x, d x ≤ 1) {E : Set UnitTorus} (hE : MeasurableSet E)
    (hSupp : ∀ x ∉ E, d x = 0) {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    (r : ℝ) (f : UnitTorusL2) :
    let D := dampingSquareRoot d
    let Ry := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η D)
    let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
    (‖D (Ry f)‖ + r ^ 2 * ‖restrictedTorusL2 E hE f‖) ^ 2 ≤ 2 * localResolventEnergy E hE r R₀ f := by
  dsimp only
  let D := dampingSquareRoot d
  let Ry := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ η D)
  let R₀ := boundedPerturbedDomainInverse m hm (V - Complex.I • localDamping σ 0 D)
  have hD₁ : ‖D (Ry f)‖ ≤ ‖D (R₀ f)‖ :=
    norm_dampingSquareRoot_localDampedInverse_apply_le m hm V hV d hσ hη f
  have hD₂ : ‖D (R₀ f)‖ ≤ ‖restrictedTorusL2 E hE (R₀ f)‖ :=
    norm_dampingSquareRoot_apply_le_indicator d hd₁ hE hSupp (R₀ f)
  let a := ‖restrictedTorusL2 E hE (R₀ f)‖
  let c := ‖restrictedTorusL2 E hE f‖
  let b := r ^ 2 * c
  have hAdd : ‖D (Ry f)‖ + b ≤ a + b := add_le_add_right (hD₁.trans hD₂) b
  change (‖D (Ry f)‖ + b) ^ 2 ≤ 2 * (a ^ 2 + r ^ 4 * c ^ 2)
  calc
    _ ≤ (a + b) ^ 2 := pow_le_pow_left₀ (by dsimp only [b, c]; positivity) hAdd 2
    _ ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith only [sq_nonneg (a - b)]
    _ = _ := by simp only [b, mul_pow, ← pow_mul, Nat.reduceMul]

/-- The source term which is cut off in the local comparison needs only
the restriction of the source to the support of the damping. -/
theorem scaled_source_cutoff_pair_le (χ : C(UnitTorus, ℂ)) (d : C(UnitTorus, ℝ))
    {E : Set UnitTorus} (hE : MeasurableSet E) (hdSupp : ∀ x ∉ E, d x = 0)
    (hWeight : ∀ x, ‖χ x - 1‖ ≤ Real.sqrt (d x)) (r : ℝ) (f u : UnitTorusL2) :
    r ^ 2 * ‖⟪f,torusMultiplication χ u - u⟫_ℂ‖ ≤
      (‖dampingSquareRoot d u‖ + r ^ 2 * ‖restrictedTorusL2 E hE f‖) ^ 2 := by
  let w := torusMultiplication χ u - u
  let fE := restrictedTorusL2 E hE f
  have hw : ⇑w =ᵐ[(volume : Measure UnitTorus)] fun x => (χ x - 1) * u x := by
    change ⇑(torusMultiplication χ u - u) =ᵐ[(volume : Measure UnitTorus)] _
    filter_upwards [Lp.coeFn_sub (torusMultiplication χ u) u, torusMultiplication_coe χ u]
      with x ha hb
    rw [ha, Pi.sub_apply, hb, sub_mul, one_mul]
  have hfE : ⇑fE =ᵐ[(volume : Measure UnitTorus)] E.indicator (f : UnitTorus → ℂ) := by
    dsimp only [fE, restrictedTorusL2]
    exact MemLp.coeFn_toLp _
  have hPair : ⟪f,w⟫_ℂ = ⟪fE,w⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw, hfE] with x hx hxe
    by_cases h : x ∈ E
    · rw [hxe, Set.indicator_of_mem h]
    · have hZero : χ x - 1 = 0 := by
        have hB := hWeight x
        rw [hdSupp x h, Real.sqrt_zero] at hB
        exact norm_le_zero_iff.mp hB
      rw [hx, hZero, zero_mul, RCLike.inner_apply', RCLike.inner_apply', mul_zero, mul_zero]
  have hNorm : ‖w‖ ≤ ‖dampingSquareRoot d u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw, dampingSquareRoot_coe d u] with x hx hd
    rw [hx, hd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hWeight x) (norm_nonneg _)
  let a := ‖dampingSquareRoot d u‖
  let b := r ^ 2 * ‖fE‖
  change r ^ 2 * ‖⟪f,w⟫_ℂ‖ ≤ (a + b) ^ 2
  rw [hPair]
  calc
    _ ≤ r ^ 2 * (‖fE‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) fE w) (sq_nonneg r)
    _ ≤ r ^ 2 * (‖fE‖ * a) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)) (sq_nonneg r)
    _ = b * a := by dsimp only [b]; ring
    _ ≤ _ := by
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) (norm_nonneg _)
      nlinarith only [sq_nonneg (a - b), mul_nonneg ha hb]

/-- Physical localized energy at scale r. The scalar shift of the
coercive form and the cutoff derivatives are of orders r⁻² and r⁻¹. -/
theorem scaled_physical_localized_residual_energy_le
    (m : ℝ) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (ζ : C(UnitTorus, ℂ)) (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (ζ x) = ζ x)
    (hComm : ∀ x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (d : C(UnitTorus, ℝ)) (σ η : ℝ) {r L K : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hLower : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 *
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1) u⟫_ℂ).re)
    (hWeight : ∀ x, ‖ζ x‖ ≤ Real.sqrt (d x))
    (hDerivative : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ (K / r) * Real.sqrt (d x))
    (u : UnitTorusDomain) (p : UnitTorusL2)
    (hResidual : boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η (dampingSquareRoot d)) u = p)
    (hSupport : ∀ᵐ x ∂(volume : Measure UnitTorus), ζ x ≠ 1 → p x = 0) :
    let A := boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1)
    (r * shiftedFormNorm A (unitDomainCutoff ζ hζ u)) ^ 2 ≤
      r ^ 2 * ‖⟪(u : UnitTorusL2),p⟫_ℂ‖ + (L + 4 * K ^ 2) * ‖dampingSquareRoot d (u : UnitTorusL2)‖ ^ 2 := by
  let A := boundedPerturbedDomainOperator m (V + ((L / r ^ 2 : ℝ) : ℂ) • 1)
  have hPos (v : UnitTorusDomain) : ‖(v : UnitTorusL2)‖ ^ 2 ≤ (⟪(v : UnitTorusL2),A v⟫_ℂ).re := by
    have hNonneg : 0 ≤ (⟪(v : UnitTorusL2),A v⟫_ℂ).re :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hLower v)) (pow_pos hr 2)
    exact (hLower v).trans (mul_le_of_le_one_left hNonneg (pow_le_one₀ hr.le hr₁))
  have h := physical_shiftedFormNorm_sq_le_localized_residual m V hV ζ hζ hReal hComm d σ η
    (div_nonneg hL (sq_nonneg r)) (div_nonneg hK hr.le) hPos hWeight hDerivative u p hResidual hSupport
  change (r * shiftedFormNorm A (unitDomainCutoff ζ hζ u)) ^ 2 ≤ _
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans_eq
  field_simp [hr.ne']
  ring

/-- Coercivity at inverse squared radius bounds the physical local norm
by the rescaled form norm. -/
theorem norm_le_scaledShiftedFormNorm (A : UnitTorusDomain →ₗ[ℂ] UnitTorusL2)
    {r : ℝ} (hr : 0 ≤ r)
    (hLower : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      r ^ 2 * (⟪(u : UnitTorusL2),A u⟫_ℂ).re) (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖ ≤ r * shiftedFormNorm A u := by
  have h := Real.sqrt_le_sqrt (hLower u)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at h

private theorem norm_source_cutoff_le_restrict (χ : C(UnitTorus, ℂ))
    {E : Set UnitTorus} (hE : MeasurableSet E)
    (hWeight : ∀ x, ‖1 - χ x‖ ≤ 1) (hSupp : ∀ x ∉ E, χ x = 1) (f : UnitTorusL2) :
    ‖f - torusMultiplication χ f‖ ≤ ‖restrictedTorusL2 E hE f‖ := by
  have hfE : ⇑(restrictedTorusL2 E hE f) =ᵐ[(volume : Measure UnitTorus)]
      E.indicator (f : UnitTorus → ℂ) := by
    unfold restrictedTorusL2
    exact MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub f (torusMultiplication χ f), torusMultiplication_coe χ f, hfE]
    with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]
  have hEq : f x - χ x * f x = (1 - χ x) * f x := by rw [sub_mul, one_mul]
  rw [hEq, norm_mul]
  by_cases hx : x ∈ E
  · rw [Set.indicator_of_mem hx]
    exact mul_le_of_le_one_left (norm_nonneg _) (hWeight x)
  · simp [Set.indicator_of_not_mem hx, hSupp x hx]

private theorem inner_source_cutoff_eq_localized (χ ζ : C(UnitTorus, ℂ)) (f v : UnitTorusL2)
    (hSupp : ∀ x, χ x ≠ 1 → ζ x = 1) :
    ⟪v,f - torusMultiplication χ f⟫_ℂ = ⟪torusMultiplication ζ v,f - torusMultiplication χ f⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (torusMultiplication χ f), torusMultiplication_coe χ f,
    torusMultiplication_coe ζ v] with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]
  by_cases hx : χ x = 1
  · rw [hx, one_mul, sub_self, RCLike.inner_apply', RCLike.inner_apply', mul_zero, mul_zero]
  · rw [hSupp x hx, one_mul]

/-- Localized residual duality using the actual annular commutator and
the restriction of the source. Both sides are expressed in rescaled units. -/
theorem scaled_residual_dual_le
    (m : ℝ) (V : UnitTorusOperator) (χ ζ θ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
    (hθ : ContDiff ℝ ∞ (fun x => θ (torusProjection4 1 x)))
    (hζReal : ∀ x, conj (ζ x) = ζ x) (hχReal : ∀ x, conj (χ x) = χ x)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hComm : ∀ x, V (torusMultiplication χ x) = torusMultiplication χ (V x))
    (hSupport : ∀ (j : Fin 4) x, unitCutoffJet χ j 1 x ≠ 0 ∨ unitCutoffJet χ j 2 x ≠ 0 →
      ζ x = 1 ∧ θ x = 1 ∧ unitCutoffJet θ j 1 x = 0)
    {r C K N : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hC : 0 ≤ C)
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      r ^ 2 * (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m V u⟫_ℂ).re)
    (hχBound : ∀ u : UnitTorusDomain,
      shiftedFormNorm (boundedPerturbedDomainOperator m V) (unitDomainCutoff χ hχ u) ≤
        C * shiftedFormNorm (boundedPerturbedDomainOperator m V) u)
    {E : Set UnitTorus} (hE : MeasurableSet E)
    (hSrcWeight : ∀ x, ‖1 - χ x‖ ≤ 1) (hSrcSupp : ∀ x ∉ E, χ x = 1)
    (hSrcLocal : ∀ x, χ x ≠ 1 → ζ x = 1)
    (u v : UnitTorusDomain) (f : UnitTorusL2)
    (hAnn : r * shiftedFormNorm (boundedPerturbedDomainOperator m V) (unitDomainCutoff θ hθ u) ≤ K * N)
    (hN : r ^ 2 * ‖restrictedTorusL2 E hE f‖ ≤ N) :
    let A := boundedPerturbedDomainOperator m V
    let p := (f - torusMultiplication χ f) - cutoffCommutator m χ hχ u
    r ^ 2 * ‖⟪(v : UnitTorusL2),p⟫_ℂ‖ ≤ (1 + 2 * C * K) * N *
      (r * shiftedFormNorm A (unitDomainCutoff ζ hζ v)) := by
  let A := boundedPerturbedDomainOperator m V
  let a := f - torusMultiplication χ f
  let b := cutoffCommutator m χ hχ u
  let X := r * shiftedFormNorm A (unitDomainCutoff ζ hζ v)
  have hX : 0 ≤ X := mul_nonneg hr.le (shiftedFormNorm_nonneg _ _)
  have hPos₁ (x : UnitTorusDomain) : ‖(x : UnitTorusL2)‖ ^ 2 ≤ (⟪(x : UnitTorusL2),A x⟫_ℂ).re := by
    have hNonneg : 0 ≤ (⟪(x : UnitTorusL2),A x⟫_ℂ).re :=
      nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hPos x)) (pow_pos hr 2)
    exact (hPos x).trans (mul_le_of_le_one_left hNonneg (pow_le_one₀ hr.le hr₁))
  have hSrc : r ^ 2 * ‖⟪(v : UnitTorusL2),a⟫_ℂ‖ ≤ N * X := by
    dsimp only [a]
    rw [inner_source_cutoff_eq_localized χ ζ f (v : UnitTorusL2) hSrcLocal]
    have hCS := norm_inner_le_norm (𝕜 := ℂ) (torusMultiplication ζ (v : UnitTorusL2))
      (f - torusMultiplication χ f)
    have hVnorm : ‖torusMultiplication ζ (v : UnitTorusL2)‖ ≤ X :=
      norm_le_scaledShiftedFormNorm A hr.le hPos (unitDomainCutoff ζ hζ v)
    calc
      _ ≤ r ^ 2 * (‖torusMultiplication ζ (v : UnitTorusL2)‖ * ‖f - torusMultiplication χ f‖) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg r)
      _ ≤ r ^ 2 * (X * ‖restrictedTorusL2 E hE f‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hVnorm (norm_source_cutoff_le_restrict χ hE hSrcWeight hSrcSupp f) (norm_nonneg _) hX)
          (sq_nonneg r)
      _ = (r ^ 2 * ‖restrictedTorusL2 E hE f‖) * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN hX
  have hCom : r ^ 2 * ‖⟪(v : UnitTorusL2),b⟫_ℂ‖ ≤ 2 * C * (K * N) * X := by
    have hPair := norm_inner_cutoffCommutator_annular_le m V χ ζ θ hχ hζ hθ
      hζReal hχReal hV hComm hSupport hPos₁ hχBound u v
    calc
      _ ≤ r ^ 2 * (2 * C * shiftedFormNorm A (unitDomainCutoff ζ hζ v) *
          shiftedFormNorm A (unitDomainCutoff θ hθ u)) := mul_le_mul_of_nonneg_left hPair (sq_nonneg r)
      _ = 2 * C * (r * shiftedFormNorm A (unitDomainCutoff θ hθ u)) * X := by
        dsimp only [X]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAnn (mul_nonneg zero_le_two hC)) hX
  change r ^ 2 * ‖⟪(v : UnitTorusL2),a - b⟫_ℂ‖ ≤ (1 + 2 * C * K) * N * X
  rw [inner_sub_right]
  calc
    _ ≤ r ^ 2 * (‖⟪(v : UnitTorusL2),a⟫_ℂ‖ + ‖⟪(v : UnitTorusL2),b⟫_ℂ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg r)
    _ ≤ N * X + 2 * C * (K * N) * X := by rw [mul_add]; exact add_le_add hSrc hCom
    _ = _ := by ring

/-- Close the local estimate in physical coordinates. The energy norm
and each residual pairing in the local assumptions are taken in units
rescaled by r², so the physical pairing has the prefactor r⁻². -/
theorem norm_scaled_localDampedDomainInverse_transfer_le
    (m : ℝ) (V D : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ) (hD : ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ)
    {σ r a : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (ha : 0 < a) (ha₁ : a ≤ 1) {R : UnitTorusOperator}
    (hR : IsDomainInverse
      (boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ (a / r ^ 2) D)) R)
    (J : UnitTorusL2 →+ UnitTorusL2) (f u : UnitTorusL2) (v w : UnitTorusDomain)
    (hJ : R.adjoint f = J (R f)) (hw : (w : UnitTorusL2) = R f - (v : UnitTorusL2))
    {X N C : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hCut : r ^ 2 * ‖⟪f,(v : UnitTorusL2) - u⟫_ℂ‖ ≤ N ^ 2)
    (hLocal :
      let p := f - boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ (a / r ^ 2) D) v
      r ^ 2 * ‖⟪(w : UnitTorusL2),p⟫_ℂ‖ ≤ C * N * X ∧
      r ^ 2 * ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖ ≤ C * N * X ∧
      r ^ 2 * ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖ ≤ C * N ^ 2 ∧
      X ^ 2 ≤ C * (r ^ 2 * ‖⟪(w : UnitTorusL2),p⟫_ℂ‖ + ‖D (w : UnitTorusL2)‖ ^ 2)) :
    ‖⟪f,R f - u⟫_ℂ‖ ≤ (1 + C + 2 * C ^ 3) * (r ^ 2)⁻¹ * a⁻¹ * N ^ 2 := by
  let A := boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ (a / r ^ 2) D)
  let p := f - A v
  obtain ⟨hParam, hParamJ, hTest, hEnergy⟩ := hLocal
  have hW : A w = p := by
    let w₀ : UnitTorusDomain := ⟨R f,hR.inDomain f⟩
    have hW₀ : w = w₀ - v := Subtype.ext hw
    rw [hW₀, map_sub, hR.apply_inverse f]
  have hAbs := damping_mul_norm_sq_le_residual m V D hV hD hσ (η := a / r ^ 2) w
  change a / r ^ 2 * ‖D (w : UnitTorusL2)‖ ^ 2 ≤ ‖⟪(w : UnitTorusL2),A w⟫_ℂ‖ at hAbs
  rw [hW, div_mul_eq_mul_div] at hAbs
  have hAbsScaled : a * ‖D (w : UnitTorusL2)‖ ^ 2 ≤ r ^ 2 * ‖⟪(w : UnitTorusL2),p⟫_ℂ‖ := by
    simpa only [mul_comm (r ^ 2)] using (div_le_iff₀ (pow_pos hr 2)).1 hAbs
  have hXBound := localized_energy_bound hX hN hC ha hAbsScaled hParam hEnergy
  have hInv : 1 ≤ a⁻¹ := by
    simpa only [mul_one] using (le_inv_mul_iff₀ ha).2 (by simpa only [mul_one] using ha₁ : a * 1 ≤ 1)
  have hUpper : r ^ 2 * ‖⟪f,R f - u⟫_ℂ‖ ≤ (1 + C + 2 * C ^ 3) * a⁻¹ * N ^ 2 := by
    have hTriangle :
        ‖⟪f,R f - u⟫_ℂ‖ ≤ (‖⟪f,(v : UnitTorusL2) - u⟫_ℂ‖ +
          ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖) + ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖ := by
      rw [localizedDomainInverse_pairing_sub hR J f u v w hJ hw]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    calc
      _ ≤ r ^ 2 * ((‖⟪f,(v : UnitTorusL2) - u⟫_ℂ‖ + ‖⟪J (v : UnitTorusL2),p⟫_ℂ‖) +
            ‖⟪J (w : UnitTorusL2),p⟫_ℂ‖) := mul_le_mul_of_nonneg_left hTriangle (sq_nonneg r)
      _ ≤ (N ^ 2 + C * N ^ 2) + C * N * X := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add hCut hTest) hParamJ
      _ ≤ (N ^ 2 + C * N ^ 2) + C * N * (C ^ 2 * (1 + a⁻¹) * N) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hXBound (mul_nonneg hC hN)) _
      _ = (1 + C + C ^ 3 * (1 + a⁻¹)) * N ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        calc
          _ ≤ ((1 + C) * a⁻¹) + C ^ 3 * (a⁻¹ + a⁻¹) :=
            add_le_add (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hInv (by positivity : 0 ≤ 1 + C))
              (mul_le_mul_of_nonneg_left (add_le_add_right hInv _) (by positivity))
          _ = _ := by ring
  have hScaled := (le_inv_mul_iff₀ (pow_pos hr 2)).2 hUpper
  convert hScaled using 1
  ring

/-- Finite-probe exponential estimate with the exact geometric powers
r⁻² /(g² y) in the paper. -/
theorem norm_localResolventPhase_scaled_transfer_le
    {J : Type*} (s : Finset J) (Q Q' : J → ℂ) (N : J → ℝ)
    {r y g C : ℝ} (_hr : 0 < r) (_hy : 0 < y) (hg : 0 < g)
    (hQ : ∀ j ∈ s, 0 ≤ (Q j).im) (hQ' : ∀ j ∈ s, 0 ≤ (Q' j).im)
    (hBound : ∀ j ∈ s, ‖Q' j - Q j‖ ≤ C * (r ^ 2)⁻¹ * (y * g)⁻¹ * N j) :
    ‖Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, Q' j) * Complex.I) -
        Complex.exp ((g⁻¹ : ℂ) * (∑ j ∈ s, Q j) * Complex.I)‖ ≤
      C * (r ^ 2)⁻¹ / (g ^ 2 * y) * ∑ j ∈ s, N j := by
  refine (norm_localResolventPhase_sub_le s Q Q' hg hQ hQ').trans ?_
  calc
    _ ≤ g⁻¹ * ∑ j ∈ s, C * (r ^ 2)⁻¹ * (y * g)⁻¹ * N j :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hBound) (inv_nonneg.mpr hg.le)
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
      ring

end FixedMass
