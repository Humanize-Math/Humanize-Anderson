import FixedMass.PhysicalInverseLocalCutoff
import FixedMass.PhysicalInverseLocalForm

/-! Local energy estimates for the physical damped Fourier operator. -/

open Function MeasureTheory PAM4D Submodule
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem inner_cutoff_sq_eq_of_ae_support (ζ : C(UnitTorus, ℂ)) (w p : UnitTorusL2)
    (hSupport : ∀ᵐ x ∂(volume : Measure UnitTorus), ζ x ≠ 1 → p x = 0) :
    ⟪torusMultiplication ζ (torusMultiplication ζ w),p⟫_ℂ = ⟪w,p⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusMultiplication_coe ζ (torusMultiplication ζ w),
    torusMultiplication_coe ζ w, hSupport] with x h₁ h₂ hs
  rw [h₁, h₂, RCLike.inner_apply', RCLike.inner_apply']
  by_cases hx : ζ x = 1
  · rw [hx, one_mul, one_mul]
  · rw [hs hx, mul_zero, mul_zero]

theorem norm_torusMultiplication_apply_le_dampingSquareRoot
    (ζ : C(UnitTorus, ℂ)) (d : C(UnitTorus, ℝ))
    (hWeight : ∀ x, ‖ζ x‖ ≤ Real.sqrt (d x)) (u : UnitTorusL2) :
    ‖torusMultiplication ζ u‖ ≤ ‖dampingSquareRoot d u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [torusMultiplication_coe ζ u, dampingSquareRoot_coe d u] with x hx hd
  rw [hx, hd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hWeight x) (norm_nonneg _)

theorem dampingSquareRoot_commutes_torusMultiplication
    (d : C(UnitTorus, ℝ)) (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
    dampingSquareRoot d (torusMultiplication ζ u) = torusMultiplication ζ (dampingSquareRoot d u) := by
  apply Lp.ext
  filter_upwards [dampingSquareRoot_coe d (torusMultiplication ζ u),
    torusMultiplication_coe ζ u, torusMultiplication_coe ζ (dampingSquareRoot d u),
    dampingSquareRoot_coe d u] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

theorem localDamping_commutes_torusMultiplication (σ η : ℝ) (d : C(UnitTorus, ℝ))
    (ζ : C(UnitTorus, ℂ)) (u : UnitTorusL2) :
    localDamping σ η (dampingSquareRoot d) (torusMultiplication ζ u) =
      torusMultiplication ζ (localDamping σ η (dampingSquareRoot d) u) := by
  simp only [localDamping, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, map_add, map_smul,
    dampingSquareRoot_commutes_torusMultiplication]

private theorem unitTorusL2_coeFn_sum {J : Type*} (s : Finset J) (f : J → UnitTorusL2) :
    ⇑(∑ j ∈ s, f j) =ᵐ[(volume : Measure UnitTorus)] fun x => ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using (Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus))
  | @insert j s hj hSum =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i), hSum] with x hx hxs
    rw [hx, Pi.add_apply, hxs]

/-- Differential commutator with a smooth cutoff on the common domain. -/
def cutoffCommutator (m : ℝ) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) : UnitTorusL2 :=
  bareDomainOperator m (unitDomainCutoff χ hχ u) - torusMultiplication χ (bareDomainOperator m u)

private theorem cutoffCommutator_coe (m : ℝ) (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (u : UnitTorusDomain) :
    ⇑(cutoffCommutator m χ hχ u) =ᵐ[(volume : Measure UnitTorus)] fun x =>
      -(∑ j : Fin 4, (2 * unitCutoffJet χ j 1 x * unitDomainDerivative j u x +
        unitCutoffJet χ j 2 x * (u : UnitTorusL2) x)) := by
  let g (j : Fin 4) : UnitTorusL2 :=
    (2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u) +
      unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)
  have h : cutoffCommutator m χ hχ u = -(∑ j : Fin 4, g j) := by
    rw [cutoffCommutator, bareDomainOperator_unitDomainCutoff]
    dsimp only [g]
    abel
  rw [h]
  have hg (j : Fin 4) : ∀ᵐ x ∂(volume : Measure UnitTorus), g j x =
      2 * unitCutoffJet χ j 1 x * unitDomainDerivative j u x + unitCutoffJet χ j 2 x * (u : UnitTorusL2) x := by
    let v := unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u)
    let w := unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)
    filter_upwards [Lp.coeFn_add ((2 : ℂ) • v) w, Lp.coeFn_smul (2 : ℂ) v,
      unitCutoffJetMultiplier_coe χ hχ j 1 (unitDomainDerivative j u),
      unitCutoffJetMultiplier_coe χ hχ j 2 (u : UnitTorusL2)] with x hAdd hSmul h₁ h₂
    change (((2 : ℂ) • v + w : UnitTorusL2) x) = _
    rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, smul_eq_mul, h₁, h₂, mul_assoc]
  filter_upwards [Lp.coeFn_neg (∑ j : Fin 4, g j),
    unitTorusL2_coeFn_sum Finset.univ g, ae_all_iff.2 hg] with x hNeg hSum hJet
  rw [hNeg, Pi.neg_apply, hSum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hJet j

/-- In the annular commutator pairing both arguments may be localized
where the cutoff derivatives are supported. -/
theorem inner_cutoffCommutator_eq_annular
    (m : ℝ) (χ ζ θ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hθ : ContDiff ℝ ∞ (fun x => θ (torusProjection4 1 x)))
    (hζReal : ∀ x, conj (ζ x) = ζ x)
    (hSupport : ∀ (j : Fin 4) x, unitCutoffJet χ j 1 x ≠ 0 ∨ unitCutoffJet χ j 2 x ≠ 0 →
      ζ x = 1 ∧ θ x = 1 ∧ unitCutoffJet θ j 1 x = 0)
    (u : UnitTorusDomain) (v : UnitTorusL2) :
    ⟪v,cutoffCommutator m χ hχ u⟫_ℂ =
      ⟪torusMultiplication ζ v,cutoffCommutator m χ hχ (unitDomainCutoff θ hθ u)⟫_ℂ := by
  let w := unitDomainCutoff θ hθ u
  have hw : ⇑(w : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] fun x => θ x * (u : UnitTorusL2) x :=
    torusMultiplication_coe θ (u : UnitTorusL2)
  have hDer (j : Fin 4) : ⇑(unitDomainDerivative j w) =ᵐ[(volume : Measure UnitTorus)] fun x =>
      θ x * unitDomainDerivative j u x + unitCutoffJet θ j 1 x * (u : UnitTorusL2) x := by
    dsimp only [w]
    rw [unitDomainDerivative_unitDomainCutoff]
    filter_upwards [Lp.coeFn_add (torusMultiplication θ (unitDomainDerivative j u))
      (unitCutoffJetMultiplier θ hθ j 1 (u : UnitTorusL2)),
      torusMultiplication_coe θ (unitDomainDerivative j u),
      unitCutoffJetMultiplier_coe θ hθ j 1 (u : UnitTorusL2)]
      with x ha h₁ h₂
    rw [ha, Pi.add_apply, h₁, h₂]
  have hEq : cutoffCommutator m χ hχ u = torusMultiplication ζ (cutoffCommutator m χ hχ w) := by
    apply Lp.ext
    filter_upwards [cutoffCommutator_coe m χ hχ u, cutoffCommutator_coe m χ hχ w,
      torusMultiplication_coe ζ (cutoffCommutator m χ hχ w), hw, ae_all_iff.2 hDer]
      with x h₁ h₂ h₃ h₄ hD
    rw [h₁, h₃, h₂, mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hD j, h₄]
    by_cases h : unitCutoffJet χ j 1 x ≠ 0 ∨ unitCutoffJet χ j 2 x ≠ 0
    · obtain ⟨hζ, hθ, hθ₁⟩ := hSupport j x h
      simp [hζ, hθ, hθ₁]
    · push_neg at h
      simp [h.1, h.2]
  rw [hEq, torusMultiplication_symmetric ζ hζReal]

theorem norm_inner_cutoffCommutator_annular_le
    (m : ℝ) (V : UnitTorusOperator) (χ ζ θ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
    (hθ : ContDiff ℝ ∞ (fun x => θ (torusProjection4 1 x)))
    (hζReal : ∀ x, conj (ζ x) = ζ x) (hχReal : ∀ x, conj (χ x) = χ x)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hComm : ∀ x, V (torusMultiplication χ x) = torusMultiplication χ (V x))
    (hSupport : ∀ (j : Fin 4) x, unitCutoffJet χ j 1 x ≠ 0 ∨ unitCutoffJet χ j 2 x ≠ 0 →
      ζ x = 1 ∧ θ x = 1 ∧ unitCutoffJet θ j 1 x = 0)
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m V u⟫_ℂ).re)
    {C : ℝ} (hχBound : ∀ u : UnitTorusDomain,
      shiftedFormNorm (boundedPerturbedDomainOperator m V) (unitDomainCutoff χ hχ u) ≤
        C * shiftedFormNorm (boundedPerturbedDomainOperator m V) u)
    (u v : UnitTorusDomain) :
    let A := boundedPerturbedDomainOperator m V
    ‖⟪(v : UnitTorusL2),cutoffCommutator m χ hχ u⟫_ℂ‖ ≤
      2 * C * shiftedFormNorm A (unitDomainCutoff ζ hζ v) * shiftedFormNorm A (unitDomainCutoff θ hθ u) := by
  let A := boundedPerturbedDomainOperator m V
  let e := unitDomainCutoff χ hχ
  let uθ := unitDomainCutoff θ hθ u
  let vζ := unitDomainCutoff ζ hζ v
  have hSym (u v : UnitTorusDomain) : ⟪A u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),A v⟫_ℂ := by
    simp only [A, boundedPerturbedDomainOperator_apply, inner_add_left, inner_add_right,
      bareDomainOperator_inner_symmetric, hV]
  have hW : cutoffCommutator m χ hχ uθ = A (e uθ) - torusMultiplication χ (A uθ) := by
    simp only [A, e, cutoffCommutator, boundedPerturbedDomainOperator_apply, unitDomainCutoff_coe, hComm, map_add]
    abel
  have hχSym (x y : UnitTorusL2) : ⟪torusMultiplication χ x,y⟫_ℂ = ⟪x,torusMultiplication χ y⟫_ℂ :=
    (torusMultiplication_symmetric χ hχReal x y).symm
  change ‖⟪(v : UnitTorusL2),cutoffCommutator m χ hχ u⟫_ℂ‖ ≤
    2 * C * shiftedFormNorm A vζ * shiftedFormNorm A uθ
  rw [inner_cutoffCommutator_eq_annular m χ ζ θ hχ hθ hζReal hSupport u (v : UnitTorusL2)]
  change ‖⟪(vζ : UnitTorusL2),cutoffCommutator m χ hχ uθ⟫_ℂ‖ ≤ _
  rw [hW]
  exact norm_shiftedForm_commutator_le A hSym hPos (torusMultiplication χ) hχSym uθ vζ (e uθ) (e vζ)
    (unitDomainCutoff_coe χ hχ uθ) (unitDomainCutoff_coe χ hχ vζ) (hχBound uθ) (hχBound vζ)

theorem ae_localized_residual_support
    (m : ℝ) (χ ζ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (u : UnitTorusDomain) (f : UnitTorusL2)
    (hSupport : ∀ x, ζ x ≠ 1 → χ x = 1 ∧ ∀ j, unitCutoffJet χ j 1 x = 0 ∧ unitCutoffJet χ j 2 x = 0) :
    let p := (f - torusMultiplication χ f) -
      (bareDomainOperator m (unitDomainCutoff χ hχ u) - torusMultiplication χ (bareDomainOperator m u))
    ∀ᵐ x ∂(volume : Measure UnitTorus), ζ x ≠ 1 → p x = 0 := by
  dsimp only
  let g (j : Fin 4) : UnitTorusL2 :=
    (2 : ℂ) • unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u) +
      unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)
  have hComm : bareDomainOperator m (unitDomainCutoff χ hχ u) -
      torusMultiplication χ (bareDomainOperator m u) = -(∑ j : Fin 4, g j) := by
    rw [bareDomainOperator_unitDomainCutoff]
    dsimp only [g]
    abel
  rw [hComm, sub_neg_eq_add]
  let b := f - torusMultiplication χ f
  change ∀ᵐ x ∂(volume : Measure UnitTorus), ζ x ≠ 1 → (b + ∑ j : Fin 4, g j) x = 0
  have hG (j : Fin 4) : ∀ᵐ x ∂(volume : Measure UnitTorus),
      ζ x ≠ 1 → g j x = 0 := by
    let v := unitCutoffJetMultiplier χ hχ j 1 (unitDomainDerivative j u)
    let w := unitCutoffJetMultiplier χ hχ j 2 (u : UnitTorusL2)
    filter_upwards [Lp.coeFn_add ((2 : ℂ) • v) w, Lp.coeFn_smul (2 : ℂ) v,
      unitCutoffJetMultiplier_coe χ hχ j 1 (unitDomainDerivative j u),
      unitCutoffJetMultiplier_coe χ hχ j 2 (u : UnitTorusL2)] with x hAdd hSmul h₁ h₂
    intro hx
    have h := (hSupport x hx).2 j
    change (((2 : ℂ) • v + w : UnitTorusL2) x) = 0
    rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, h₁, h₂, h.1, h.2, zero_mul, zero_mul, smul_zero, add_zero]
  filter_upwards [Lp.coeFn_add b (∑ j : Fin 4, g j), Lp.coeFn_sub f (torusMultiplication χ f),
    torusMultiplication_coe χ f, unitTorusL2_coeFn_sum Finset.univ g, ae_all_iff.2 hG] with x h₁ h₂ h₃ h₄ hg
  intro hx
  have hB := (hSupport x hx).1
  rw [h₁, Pi.add_apply]
  change (f - torusMultiplication χ f) x + (∑ j : Fin 4, g j) x = _
  rw [h₂, Pi.sub_apply, h₃, hB, one_mul, sub_self, zero_add, h₄]
  exact Finset.sum_eq_zero fun j _ => hg j hx

/-- Local real energy estimate for the actual operator with imaginary
multiplication. Geometric support enters through the cutoff and gradient
weights and the support of the given residual. -/
theorem physical_shiftedFormNorm_sq_le_localized_residual
    (m : ℝ) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (ζ : C(UnitTorus, ℂ)) (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (ζ x) = ζ x)
    (hComm : ∀ x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (d : C(UnitTorus, ℝ)) (σ η : ℝ) {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hLower : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m (V + (α : ℂ) • 1) u⟫_ℂ).re)
    (hWeight : ∀ x, ‖ζ x‖ ≤ Real.sqrt (d x))
    (hDerivative : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ K * Real.sqrt (d x))
    (u : UnitTorusDomain) (p : UnitTorusL2)
    (hResidual : boundedPerturbedDomainOperator m (V - Complex.I • localDamping σ η (dampingSquareRoot d)) u = p)
    (hSupport : ∀ᵐ x ∂(volume : Measure UnitTorus), ζ x ≠ 1 → p x = 0) :
    shiftedFormNorm (boundedPerturbedDomainOperator m (V + (α : ℂ) • 1)) (unitDomainCutoff ζ hζ u) ^ 2 ≤
      ‖⟪(u : UnitTorusL2),p⟫_ℂ‖ + (α + 4 * K ^ 2) * ‖dampingSquareRoot d (u : UnitTorusL2)‖ ^ 2 := by
  let W : UnitTorusOperator := V + (α : ℂ) • 1
  let A := boundedPerturbedDomainOperator m W
  let M := torusMultiplication ζ
  let Q := localDamping σ η (dampingSquareRoot d)
  let e := unitDomainCutoff ζ hζ
  have hWSym (x y : UnitTorusL2) : ⟪W x,y⟫_ℂ = ⟪x,W y⟫_ℂ := by
    simp only [W, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hV]
  have hASym (x y : UnitTorusDomain) :
      ⟪A x,(y : UnitTorusL2)⟫_ℂ = ⟪(x : UnitTorusL2),A y⟫_ℂ := by
    simp only [A, boundedPerturbedDomainOperator_apply, inner_add_left, inner_add_right,
      bareDomainOperator_inner_symmetric, hWSym]
  have hMSym (x y : UnitTorusL2) : ⟪M x,y⟫_ℂ = ⟪x,M y⟫_ℂ :=
    (torusMultiplication_symmetric ζ hReal x y).symm
  have hQSym := localDamping_inner_symmetric σ η (dampingSquareRoot d) (dampingSquareRoot_inner_symmetric d)
  have hAW (x : UnitTorusL2) : W (M x) = M (W x) := by
    simp only [W, M, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, hComm]
  have hEquation : A u = p + (α : ℂ) • (u : UnitTorusL2) + Complex.I • Q (u : UnitTorusL2) := by
    rw [← hResidual]
    simp only [A, W, Q, boundedPerturbedDomainOperator_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    abel
  have hSource : ⟪(e (e u) : UnitTorusL2),p⟫_ℂ = ⟪(u : UnitTorusL2),p⟫_ℂ := by
    dsimp only [e]
    rw [unitDomainCutoff_coe, unitDomainCutoff_coe]
    exact inner_cutoff_sq_eq_of_ae_support ζ (u : UnitTorusL2) p hSupport
  have hErr : -(⟪(u : UnitTorusL2),A (e (e u)) -
      (M (A (e u)) + M (A (e u))) + M (M (A u))⟫_ℂ).re / 2 ≤
      (4 * K ^ 2) * ‖dampingSquareRoot d (u : UnitTorusL2)‖ ^ 2 := by
    rw [show A (e (e u)) - (M (A (e u)) + M (A (e u))) + M (M (A u)) =
      bareDomainOperator m (e (e u)) -
        (M (bareDomainOperator m (e u)) + M (bareDomainOperator m (e u))) +
          M (M (bareDomainOperator m u)) from
      boundedPerturbedDomainOperator_cutoff_double_commutator m W ζ hζ hAW u]
    exact bareDomainOperator_cutoff_double_commutator_error_le m ζ hζ hReal d hK hDerivative u
  exact shiftedFormNorm_sq_le_localized_residual A hASym hLower M Q (dampingSquareRoot d)
    hMSym hQSym (fun x => (localDamping_commutes_torusMultiplication σ η d ζ x).symm)
    e (unitDomainCutoff_coe ζ hζ) u hα p hEquation hSource
    (norm_torusMultiplication_apply_le_dampingSquareRoot ζ d hWeight (u : UnitTorusL2)) hErr

private theorem dampingSquareRoot_one_apply (u : UnitTorusL2) :
    dampingSquareRoot (1 : C(UnitTorus, ℝ)) u = u := by
  apply Lp.ext
  filter_upwards [dampingSquareRoot_coe (1 : C(UnitTorus, ℝ)) u] with x hx
  rw [hx, ContinuousMap.one_apply, Real.sqrt_one, Complex.ofReal_one, one_mul]

/-- Localizing a coercive physical form with a two-cutoff partition gives
an operator-independent form norm bound. -/
theorem physical_shiftedFormNorm_cutoff_le_of_partition
    (m : ℝ) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hComm : ∀ (ζ : C(UnitTorus, ℂ)) x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m V u⟫_ℂ).re)
    (ζ₁ ζ₂ : C(UnitTorus, ℂ))
    (hζ₁ : ContDiff ℝ ∞ (fun x => ζ₁ (torusProjection4 1 x)))
    (hζ₂ : ContDiff ℝ ∞ (fun x => ζ₂ (torusProjection4 1 x)))
    (hReal₁ : ∀ x, conj (ζ₁ x) = ζ₁ x) (hReal₂ : ∀ x, conj (ζ₂ x) = ζ₂ x)
    (hPartition : ∀ x, ζ₁ x * ζ₁ x + ζ₂ x * ζ₂ x = 1)
    {K : ℝ} (hK : 0 ≤ K) (h₁ : ∀ j x, ‖unitCutoffJet ζ₁ j 1 x‖ ≤ K)
    (h₂ : ∀ j x, ‖unitCutoffJet ζ₂ j 1 x‖ ≤ K) (u : UnitTorusDomain) :
    let A := boundedPerturbedDomainOperator m V
    shiftedFormNorm A (unitDomainCutoff ζ₁ hζ₁ u) ≤
      Real.sqrt (1 + 8 * K ^ 2) * shiftedFormNorm A u := by
  let A := boundedPerturbedDomainOperator m V
  let e₁ := unitDomainCutoff ζ₁ hζ₁
  let e₂ := unitDomainCutoff ζ₂ hζ₂
  have hASym (x y : UnitTorusDomain) : ⟪A x,(y : UnitTorusL2)⟫_ℂ = ⟪(x : UnitTorusL2),A y⟫_ℂ := by
    simp only [A, boundedPerturbedDomainOperator_apply, inner_add_left, inner_add_right,
      bareDomainOperator_inner_symmetric, hV]
  have hBound (ζ : C(UnitTorus, ℂ)) (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
      (hR : ∀ x, conj (ζ x) = ζ x) (hD : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ K) :
      let e := unitDomainCutoff ζ hζ
      (⟪(e u : UnitTorusL2),A (e u)⟫_ℂ).re ≤
        (⟪(e (e u) : UnitTorusL2),A u⟫_ℂ).re + (4 * K ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 := by
    let M := torusMultiplication ζ
    let e := unitDomainCutoff ζ hζ
    have hMSym (x y : UnitTorusL2) : ⟪M x,y⟫_ℂ = ⟪x,M y⟫_ℂ :=
      (torusMultiplication_symmetric ζ hR x y).symm
    have hEq := re_shiftedForm_double_commutator A hASym M hMSym e (unitDomainCutoff_coe ζ hζ) u
    change (⟪(e u : UnitTorusL2),A (e u)⟫_ℂ).re ≤ _
    rw [hEq, show A (e (e u)) - (M (A (e u)) + M (A (e u))) + M (M (A u)) =
      bareDomainOperator m (e (e u)) -
        (M (bareDomainOperator m (e u)) + M (bareDomainOperator m (e u))) +
          M (M (bareDomainOperator m u)) from
      boundedPerturbedDomainOperator_cutoff_double_commutator m V ζ hζ (hComm ζ) u]
    have hErr := bareDomainOperator_cutoff_double_commutator_error_le m ζ hζ hR (1 : C(UnitTorus, ℝ))
      hK (fun j x => by simpa only [ContinuousMap.one_apply, Real.sqrt_one, mul_one] using hD j x) u
    rw [dampingSquareRoot_one_apply] at hErr
    rw [sub_eq_add_neg, ← neg_div]
    exact add_le_add_left hErr _
  have hSum :
      (e₁ (e₁ u) : UnitTorusL2) + (e₂ (e₂ u) : UnitTorusL2) = (u : UnitTorusL2) := by
    let f := (u : UnitTorusL2)
    let a := torusMultiplication ζ₁ (torusMultiplication ζ₁ f)
    let b := torusMultiplication ζ₂ (torusMultiplication ζ₂ f)
    change a + b = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_add a b, torusMultiplication_coe ζ₁ (torusMultiplication ζ₁ f),
      torusMultiplication_coe ζ₁ f, torusMultiplication_coe ζ₂ (torusMultiplication ζ₂ f),
      torusMultiplication_coe ζ₂ f] with x hAdd h₁₁ h₁₂ h₂₁ h₂₂
    rw [hAdd, Pi.add_apply, h₁₁, h₁₂, h₂₁, h₂₂, ← mul_assoc, ← mul_assoc,
      ← add_mul, hPartition x, one_mul]
  apply shiftedFormNorm_cutoff_le_of_partition A hPos u (e₁ u) (e₂ u) (by positivity)
  have hBoth := add_le_add (hBound ζ₁ hζ₁ hReal₁ h₁) (hBound ζ₂ hζ₂ hReal₂ h₂)
  calc
    _ ≤ (⟪(e₁ (e₁ u) : UnitTorusL2),A u⟫_ℂ).re +
        (⟪(e₂ (e₂ u) : UnitTorusL2),A u⟫_ℂ).re + (8 * K ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 := by
      convert hBoth using 1
      ring
    _ = _ := by rw [← Complex.add_re, ← inner_add_left, hSum]

end FixedMass
