import FixedMass.PhysicalInverseLocalEnergy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The smooth two-cutoff partition used in the IMS multiplier bound. -/

open Function MeasureTheory PAM4D Submodule
open scoped ComplexConjugate ContDiff ContinuousMap InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- First member of the partition in the proof of v9, Lemma 2.3. -/
def unitCutoffHalf (χ : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  (1 / 2 : ℂ) • χ

/-- Complement of the half-cutoff. Its radicand is bounded away from zero
when the original cutoff has absolute value at most one. -/
def unitCutoffComplement (χ : C(UnitTorus, ℂ)) : C(UnitTorus, ℂ) :=
  ⟨fun x => (Real.sqrt (1 - ((χ x).re / 2) ^ 2) : ℂ), by
    apply Complex.continuous_ofReal.comp
    apply Real.continuous_sqrt.comp
    exact continuous_const.sub (((Complex.continuous_re.comp χ.continuous).div_const 2).pow 2)⟩

private theorem unitCutoffComplement_radicand_pos (χ : C(UnitTorus, ℂ))
    (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) (x : UnitTorus) :
    0 < 1 - ((χ x).re / 2) ^ 2 := by
  have h := (Complex.abs_re_le_norm (χ x)).trans (hχ₁ x)
  have hs : (χ x).re ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [show ((χ x).re / 2) ^ 2 = (χ x).re ^ 2 / 4 by ring, hs]

theorem unitCutoffHalf_contDiff (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) :
    ContDiff ℝ ∞ (fun x => unitCutoffHalf χ (torusProjection4 1 x)) :=
  ContDiff.const_smul (1 / 2 : ℂ) hχ

theorem unitCutoffComplement_contDiff (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) :
    ContDiff ℝ ∞ (fun x => unitCutoffComplement χ (torusProjection4 1 x)) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.sqrt
  · have hRe := Complex.reCLM.contDiff.comp hχ
    have hHalf : ContDiff ℝ ∞ (fun x => (χ (torusProjection4 1 x)).re / 2) := by
      simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using ContDiff.const_smul (2 : ℝ)⁻¹ hRe
    exact contDiff_const.sub (hHalf.pow 2)
  · exact fun x => (unitCutoffComplement_radicand_pos χ hχ₁ (torusProjection4 1 x)).ne'

theorem unitCutoffHalf_real (χ : C(UnitTorus, ℂ))
    (hReal : ∀ x, conj (χ x) = χ x) (x : UnitTorus) :
    conj (unitCutoffHalf χ x) = unitCutoffHalf χ x := by
  simp only [unitCutoffHalf, ContinuousMap.smul_apply, smul_eq_mul, map_mul, map_div₀,
    map_one, map_ofNat, hReal]

theorem unitCutoffComplement_real (χ : C(UnitTorus, ℂ)) (x : UnitTorus) :
    conj (unitCutoffComplement χ x) = unitCutoffComplement χ x := Complex.conj_ofReal _

theorem unitCutoff_partition (χ : C(UnitTorus, ℂ))
    (hReal : ∀ x, conj (χ x) = χ x) (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) (x : UnitTorus) :
    unitCutoffHalf χ x * unitCutoffHalf χ x +
      unitCutoffComplement χ x * unitCutoffComplement χ x = 1 := by
  have hC : χ x = ((χ x).re : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using Complex.conj_eq_iff_im.1 (hReal x))
  have hHalf : unitCutoffHalf χ x = (((χ x).re / 2 : ℝ) : ℂ) := by
    change (1 / 2 : ℂ) * χ x = _
    conv_lhs => rw [hC]
    push_cast
    ring
  rw [hHalf]
  change (((χ x).re / 2 : ℝ) : ℂ) * (((χ x).re / 2 : ℝ) : ℂ) +
    (Real.sqrt (1 - ((χ x).re / 2) ^ 2) : ℂ) * (Real.sqrt (1 - ((χ x).re / 2) ^ 2) : ℂ) = _
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_one,
    Real.mul_self_sqrt (unitCutoffComplement_radicand_pos χ hχ₁ x).le]
  push_cast
  ring

private theorem unitCutoffJet_half (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x))) (j : Fin 4) (x : UnitTorus) :
    unitCutoffJet (unitCutoffHalf χ) j 1 x = (1 / 2 : ℂ) * unitCutoffJet χ j 1 x := by
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let z := torusRepresentative4 1 x
  change fderiv ℝ (fun y => (1 / 2 : ℂ) * χ (torusProjection4 1 y)) z d =
    (1 / 2 : ℂ) * fderiv ℝ (fun y => χ (torusProjection4 1 y)) z d
  rw [fderiv_const_mul (hχ.differentiable (by simp) z)]
  rfl

theorem norm_unitCutoffJet_partition_le (χ : C(UnitTorus, ℂ))
    (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) (j : Fin 4) (x : UnitTorus) :
    ‖unitCutoffJet (unitCutoffComplement χ) j 1 x‖ ≤ ‖unitCutoffJet (unitCutoffHalf χ) j 1 x‖ ∧
      ‖unitCutoffJet (unitCutoffHalf χ) j 1 x‖ = (1 / 2) * ‖unitCutoffJet χ j 1 x‖ := by
  let a := unitCutoffHalf χ
  let b := unitCutoffComplement χ
  let d : Coordinates 4 := Pi.single j (1 : ℝ)
  let z := torusRepresentative4 1 x
  let F (c : C(UnitTorus, ℂ)) (t : ℝ) := c (torusProjection4 1 (z + t • d))
  have hA : HasDerivAt (F a) (unitCutoffJet a j 1 x) 0 := by
    simpa only [F, d, z, unitCutoffJet, smoothDirectionalJet, zero_smul, add_zero] using
      smoothDirectionalJet_hasDerivAt d z (unitCutoffHalf_contDiff χ hχ) 0 (0 : ℝ)
  have hB : HasDerivAt (F b) (unitCutoffJet b j 1 x) 0 := by
    simpa only [F, d, z, unitCutoffJet, smoothDirectionalJet, zero_smul, add_zero] using
      smoothDirectionalJet_hasDerivAt d z (unitCutoffComplement_contDiff χ hχ hχ₁) 0 (0 : ℝ)
  have hFun : (fun t => F a t * F a t + F b t * F b t) = fun _ => 1 :=
    funext fun t => unitCutoff_partition χ hReal hχ₁ (torusProjection4 1 (z + t • d))
  have hDer := (hA.mul hA).add (hB.mul hB)
  rw [hFun] at hDer
  have hZero := hDer.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  have hProduct : a x * unitCutoffJet a j 1 x = -(b x * unitCutoffJet b j 1 x) := by
    simp only [F, zero_smul, add_zero, z, torusProjection4_representative] at hZero
    linear_combination hZero / 2
  have hNorm := congrArg (fun w : ℂ => ‖w‖) hProduct
  change ‖a x * unitCutoffJet a j 1 x‖ = ‖-(b x * unitCutoffJet b j 1 x)‖ at hNorm
  rw [norm_neg, norm_mul, norm_mul] at hNorm
  have hHalfWeight : ‖a x‖ ≤ 1 / 2 := by
    change ‖(1 / 2 : ℂ) * χ x‖ ≤ _
    have hHalfNorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
    rw [norm_mul, hHalfNorm]
    exact mul_le_of_le_one_right (by norm_num) (hχ₁ x)
  have hComplementWeight : 1 / 2 ≤ ‖b x‖ := by
    change 1 / 2 ≤ ‖(Real.sqrt (1 - ((χ x).re / 2) ^ 2) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.le_sqrt (by norm_num) (unitCutoffComplement_radicand_pos χ hχ₁ x).le).2
    have h := (Complex.abs_re_le_norm (χ x)).trans (hχ₁ x)
    have hs : (χ x).re ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
    linarith only [show ((χ x).re / 2) ^ 2 = (χ x).re ^ 2 / 4 by ring, hs]
  constructor
  · apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 1 / 2)
    calc
      _ ≤ ‖b x‖ * ‖unitCutoffJet b j 1 x‖ :=
        mul_le_mul_of_nonneg_right hComplementWeight (norm_nonneg _)
      _ = ‖a x‖ * ‖unitCutoffJet a j 1 x‖ := hNorm.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hHalfWeight (norm_nonneg _)
  · rw [unitCutoffJet_half χ hχ, norm_mul, norm_div]
    norm_num

/-- The multiplier bound of v9, Lemma 2.3, for the local physical form.
The gradient bound is expressed in units rescaled by the radius. -/
theorem scaled_physical_shiftedFormNorm_cutoff_le
    (m : ℝ) (V : UnitTorusOperator)
    (hV : ∀ x y, ⟪V x,y⟫_ℂ = ⟪x,V y⟫_ℂ)
    (hComm : ∀ (ζ : C(UnitTorus, ℂ)) x, V (torusMultiplication ζ x) = torusMultiplication ζ (V x))
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x) (hχ₁ : ∀ x, ‖χ x‖ ≤ 1)
    {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hD : ∀ j x, ‖unitCutoffJet χ j 1 x‖ ≤ K / r)
    (hPos : ∀ u : UnitTorusDomain, ‖(u : UnitTorusL2)‖ ^ 2 ≤
      r ^ 2 * (⟪(u : UnitTorusL2),boundedPerturbedDomainOperator m V u⟫_ℂ).re)
    (u : UnitTorusDomain) :
    let A := boundedPerturbedDomainOperator m V
    shiftedFormNorm A (unitDomainCutoff χ hχ u) ≤
      2 * Real.sqrt (1 + 2 * K ^ 2) * shiftedFormNorm A u := by
  let A := boundedPerturbedDomainOperator m V
  let ζ₁ := unitCutoffHalf χ
  let ζ₂ := unitCutoffComplement χ
  let hζ₁ := unitCutoffHalf_contDiff χ hχ
  let hζ₂ := unitCutoffComplement_contDiff χ hχ hχ₁
  let e₁ := unitDomainCutoff ζ₁ hζ₁
  let e₂ := unitDomainCutoff ζ₂ hζ₂
  let c := K / (2 * r)
  let q := fun v : UnitTorusDomain => (⟪(v : UnitTorusL2),A v⟫_ℂ).re
  have hNon (v : UnitTorusDomain) : 0 ≤ q v :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hPos v)) (pow_pos hr 2)
  have hC : 0 ≤ c := div_nonneg hK (mul_nonneg zero_le_two hr.le)
  have hASym (x y : UnitTorusDomain) : ⟪A x,(y : UnitTorusL2)⟫_ℂ = ⟪(x : UnitTorusL2),A y⟫_ℂ := by
    simp only [A, boundedPerturbedDomainOperator_apply, inner_add_left, inner_add_right,
      bareDomainOperator_inner_symmetric, hV]
  have hGrad₁ (j : Fin 4) (x : UnitTorus) : ‖unitCutoffJet ζ₁ j 1 x‖ ≤ c := by
    rw [show ‖unitCutoffJet ζ₁ j 1 x‖ = (1 / 2) * ‖unitCutoffJet χ j 1 x‖ from
      (norm_unitCutoffJet_partition_le χ hχ hReal hχ₁ j x).2]
    exact (mul_le_mul_of_nonneg_left (hD j x) (by norm_num)).trans_eq (by
      dsimp only [c]
      field_simp [hr.ne'])
  have hGrad₂ (j : Fin 4) (x : UnitTorus) : ‖unitCutoffJet ζ₂ j 1 x‖ ≤ c :=
    ((norm_unitCutoffJet_partition_le χ hχ hReal hχ₁ j x).1).trans (hGrad₁ j x)
  have hBound (ζ : C(UnitTorus, ℂ)) (hζ : ContDiff ℝ ∞ (fun x => ζ (torusProjection4 1 x)))
      (hR : ∀ x, conj (ζ x) = ζ x) (hDζ : ∀ j x, ‖unitCutoffJet ζ j 1 x‖ ≤ c) :
      let e := unitDomainCutoff ζ hζ
      q (e u) ≤ (⟪(e (e u) : UnitTorusL2),A u⟫_ℂ).re + (4 * c ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 := by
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
      hC (fun j x => by simpa only [ContinuousMap.one_apply, Real.sqrt_one, mul_one] using hDζ j x) u
    have hD1 : dampingSquareRoot (1 : C(UnitTorus, ℝ)) (u : UnitTorusL2) = (u : UnitTorusL2) := by
      apply Lp.ext
      filter_upwards [dampingSquareRoot_coe (1 : C(UnitTorus, ℝ)) (u : UnitTorusL2)] with x hx
      rw [hx, ContinuousMap.one_apply, Real.sqrt_one, Complex.ofReal_one, one_mul]
    rw [hD1] at hErr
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
      ← add_mul, unitCutoff_partition χ hReal hχ₁ x, one_mul]
  have hForm : q (e₁ u) ≤ (1 + 2 * K ^ 2) * q u := by
    have hBoth := add_le_add (hBound ζ₁ hζ₁ (unitCutoffHalf_real χ hReal) hGrad₁)
      (hBound ζ₂ hζ₂ (unitCutoffComplement_real χ) hGrad₂)
    have hEnergy : q (e₁ u) + q (e₂ u) ≤ q u + (8 * c ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 := by
      refine hBoth.trans_eq ?_
      have hInner :
          (⟪(e₁ (e₁ u) : UnitTorusL2),A u⟫_ℂ).re + (⟪(e₂ (e₂ u) : UnitTorusL2),A u⟫_ℂ).re = q u := by
        rw [← Complex.add_re, ← inner_add_left, hSum]
      linear_combination hInner
    calc
      _ ≤ q (e₁ u) + q (e₂ u) := le_add_of_nonneg_right (hNon (e₂ u))
      _ ≤ q u + (8 * c ^ 2) * ‖(u : UnitTorusL2)‖ ^ 2 := hEnergy
      _ ≤ q u + (8 * c ^ 2) * (r ^ 2 * q u) :=
        add_le_add_left (mul_le_mul_of_nonneg_left (hPos u) (by positivity)) _
      _ = _ := by
        dsimp only [c]
        field_simp [hr.ne']
        ring
  have hHalf : shiftedFormNorm A (e₁ u) ≤ Real.sqrt (1 + 2 * K ^ 2) * shiftedFormNorm A u := by
    change Real.sqrt (q (e₁ u)) ≤ Real.sqrt (1 + 2 * K ^ 2) * Real.sqrt (q u)
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 1 + 2 * K ^ 2)]
    exact Real.sqrt_le_sqrt hForm
  have hFull : unitDomainCutoff χ hχ u = (2 : ℂ) • e₁ u := by
    apply Subtype.ext
    change torusMultiplication χ (u : UnitTorusL2) =
      (2 : ℂ) • torusMultiplication ζ₁ (u : UnitTorusL2)
    have hOp : torusMultiplication ζ₁ = (1 / 2 : ℂ) • torusMultiplication χ := by
      simp only [ζ₁, unitCutoffHalf, ← torusMultiplicationCLM_apply, map_smul]
    rw [hOp, ContinuousLinearMap.smul_apply, smul_smul]
    norm_num
  have hScale : shiftedFormNorm A ((2 : ℂ) • e₁ u) = 2 * shiftedFormNorm A (e₁ u) := by
    have hRealQ : (⟪(((2 : ℂ) • e₁ u : UnitTorusDomain) : UnitTorusL2),A ((2 : ℂ) • e₁ u)⟫_ℂ).re =
        4 * (⟪(e₁ u : UnitTorusL2),A (e₁ u)⟫_ℂ).re := by
      simp only [Submodule.coe_smul, map_smul, inner_smul_left, inner_smul_right,
        map_ofNat, Complex.mul_re]
      norm_num
      ring
    have hFour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [shiftedFormNorm, shiftedFormNorm, hRealQ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hFour]
  change shiftedFormNorm A (unitDomainCutoff χ hχ u) ≤ _
  rw [hFull, hScale, mul_assoc]
  exact mul_le_mul_of_nonneg_left hHalf zero_le_two

end FixedMass
