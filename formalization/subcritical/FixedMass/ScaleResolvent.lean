import FixedMass.Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! The three free operators of v9, §2.1, at a positive cutoff time
`τ = r²`. The construction uses the physical Fourier basis on the unit
torus and the same domain as the massive generator. -/

open PAM4D
open scoped BigOperators InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def massiveFrequency (m : ℝ) (k : Grid 4) : ℝ :=
  m + squareSum (periodicFrequency 1 k)

theorem massiveFrequency_ge (m : ℝ) (k : Grid 4) : m ≤ massiveFrequency m k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem massiveFrequency_pos {m : ℝ} (hm : 0 < m) (k : Grid 4) :
    0 < massiveFrequency m k := hm.trans_le (massiveFrequency_ge m k)

def freeHeatSymbol (τ x : ℝ) : ℝ := Real.exp (-τ * x)

def cutoffGreenSymbol (τ x : ℝ) : ℝ := (1 - freeHeatSymbol τ x) / x

def correctionSymbol (τ x : ℝ) : ℝ := x / (Real.exp (τ * x) - 1)

theorem freeHeatSymbol_pos (τ x : ℝ) : 0 < freeHeatSymbol τ x := Real.exp_pos _

theorem freeHeatSymbol_le_one {τ x : ℝ} (hτ : 0 ≤ τ) (hx : 0 ≤ x) :
    freeHeatSymbol τ x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) hx)

theorem cutoffGreenSymbol_pos {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    0 < cutoffGreenSymbol τ x :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hτ) hx))) hx

theorem cutoffGreenSymbol_le_time {τ x : ℝ} (hx : 0 < x) :
    cutoffGreenSymbol τ x ≤ τ := by
  apply (div_le_iff₀ hx).mpr
  dsimp [freeHeatSymbol]
  linarith only [Real.add_one_le_exp (-τ * x)]

theorem correctionSymbol_pos {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    0 < correctionSymbol τ x :=
  div_pos hx (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hτ hx)))

theorem correctionSymbol_le_inv_time {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    correctionSymbol τ x ≤ τ⁻¹ := by
  apply (div_le_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hτ hx)))).mpr
  rw [← div_eq_inv_mul, le_div_iff₀ hτ]
  linarith only [Real.add_one_le_exp (τ * x)]

theorem cutoffGreenSymbol_mul_correctionSymbol {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    cutoffGreenSymbol τ x * correctionSymbol τ x = freeHeatSymbol τ x := by
  have he : Real.exp (τ * x) ≠ 0 := (Real.exp_pos _).ne'
  have hd : Real.exp (τ * x) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hτ hx))).ne'
  rw [cutoffGreenSymbol, correctionSymbol, freeHeatSymbol, neg_mul, Real.exp_neg]
  field_simp
  ring

theorem cutoffGreenSymbol_mul_mass {τ x : ℝ} (hx : 0 < x) :
    cutoffGreenSymbol τ x * x = 1 - freeHeatSymbol τ x := by
  unfold cutoffGreenSymbol
  exact div_mul_cancel₀ _ hx.ne'

theorem cutoffGreenSymbol_mul_regularized {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    cutoffGreenSymbol τ x * (x + correctionSymbol τ x) = 1 := by
  rw [mul_add, cutoffGreenSymbol_mul_mass hx, cutoffGreenSymbol_mul_correctionSymbol hτ hx,
    sub_add_cancel]

private theorem heat_symbol_bound {m τ : ℝ} (hτ : 0 < τ) (k : Grid 4) :
    ‖(freeHeatSymbol τ (massiveFrequency m k) : ℂ)‖ ≤ freeHeatSymbol τ m := by
  rw [Complex.norm_real, Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (massiveFrequency_ge m k)
    (neg_nonpos.mpr hτ.le))

private theorem cutoff_green_symbol_bound {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (k : Grid 4) :
    ‖(cutoffGreenSymbol τ (massiveFrequency m k) : ℂ)‖ ≤ τ := by
  have hk := massiveFrequency_pos hm k
  rw [Complex.norm_real, Real.norm_of_nonneg (cutoffGreenSymbol_pos hτ hk).le]
  exact cutoffGreenSymbol_le_time hk

private theorem correction_symbol_bound {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (k : Grid 4) :
    ‖(correctionSymbol τ (massiveFrequency m k) : ℂ)‖ ≤ τ⁻¹ := by
  have hk := massiveFrequency_pos hm k
  rw [Complex.norm_real, Real.norm_of_nonneg (correctionSymbol_pos hτ hk).le]
  exact correctionSymbol_le_inv_time hτ hk

/-- (P_r=e^{-r^2D}). -/
def massiveHeat (m τ : ℝ) (hτ : 0 < τ) : UnitTorusOperator :=
  torusFourierMultiplier (fun k ↦ (freeHeatSymbol τ (massiveFrequency m k) : ℂ))
    (freeHeatSymbol_pos τ m).le (heat_symbol_bound hτ)

/-- (K_r=D^{-1}(1-e^{-r^2D})). -/
def cutoffGreen (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) : UnitTorusOperator :=
  torusFourierMultiplier (fun k ↦ (cutoffGreenSymbol τ (massiveFrequency m k) : ℂ))
    hτ.le (cutoff_green_symbol_bound hm hτ)

/-- (L_r=D/(e^{r^2D}-1)) as a bounded perturbation of (D). -/
def freeCorrection (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) : UnitTorusOperator :=
  torusFourierMultiplier (fun k ↦ (correctionSymbol τ (massiveFrequency m k) : ℂ))
    (inv_nonneg.mpr hτ.le) (correction_symbol_bound hm hτ)

theorem massiveHeat_norm_le {m τ : ℝ} (hτ : 0 < τ) :
    ‖massiveHeat m τ hτ‖ ≤ freeHeatSymbol τ m :=
  torusFourierMultiplier_norm_le _ _ _

theorem cutoffGreen_norm_le {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    ‖cutoffGreen m τ hm hτ‖ ≤ τ :=
  torusFourierMultiplier_norm_le _ _ _

theorem freeCorrection_norm_le {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    ‖freeCorrection m τ hm hτ‖ ≤ τ⁻¹ :=
  torusFourierMultiplier_norm_le _ _ _

theorem massiveHeat_repr {m τ : ℝ} (hτ : 0 < τ) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (massiveHeat m τ hτ f) k =
      (freeHeatSymbol τ (massiveFrequency m k) : ℂ) * (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem cutoffGreen_repr {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (cutoffGreen m τ hm hτ f) k =
      (cutoffGreenSymbol τ (massiveFrequency m k) : ℂ) * (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem freeCorrection_repr {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (freeCorrection m τ hm hτ f) k =
      (correctionSymbol τ (massiveFrequency m k) : ℂ) * (torusOperatorFourierBasis 1).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem cutoffGreen_comp_correction {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    (cutoffGreen m τ hm hτ).comp (freeCorrection m τ hm hτ) = massiveHeat m τ hτ := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.comp_apply, cutoffGreen_repr, freeCorrection_repr, massiveHeat_repr,
    ← mul_assoc, ← Complex.ofReal_mul,
    cutoffGreenSymbol_mul_correctionSymbol hτ (massiveFrequency_pos hm k)]

private theorem bareGreen_repr {m : ℝ} (hm : 0 < m) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (bareGreen m hm f) k =
      ((massiveFrequency m k)⁻¹ : ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [bareGreen, torusFreeResolvent_repr]
  simp [torusFreeResolventSymbol, massiveFrequency]

theorem cutoffGreen_eq_bareGreen_comp {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    cutoffGreen m τ hm hτ =
      (bareGreen m hm).comp (1 - massiveHeat m τ hτ) := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [cutoffGreen_repr, ContinuousLinearMap.comp_apply, bareGreen_repr]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
    lp.coeFn_sub, Pi.sub_apply, massiveHeat_repr, cutoffGreenSymbol, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
  ring

def regularizedFree (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) : UnitTorusDomain →ₗ[ℂ] UnitTorusL2 :=
  bareDomainOperator m + (freeCorrection m τ hm hτ).toLinearMap.comp UnitTorusDomain.subtype

theorem bareDomainOperator_repr (m : ℝ) (f : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (bareDomainOperator m f) k =
      (massiveFrequency m k : ℂ) * (torusOperatorFourierBasis 1).repr (f : UnitTorusL2) k := by
  change (torusOperatorFourierBasis 1).repr
    (torusFreeGenerator 1 f + ((m : ℂ) - 1) • (f : UnitTorusL2)) k = _
  simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, torusFreeGenerator_repr, massiveFrequency, Complex.ofReal_add]
  ring

theorem regularizedFree_repr {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (regularizedFree m τ hm hτ f) k =
      ((massiveFrequency m k + correctionSymbol τ (massiveFrequency m k)) : ℂ) *
        (torusOperatorFourierBasis 1).repr (f : UnitTorusL2) k := by
  change (torusOperatorFourierBasis 1).repr
    (bareDomainOperator m f + freeCorrection m τ hm hτ (f : UnitTorusL2)) k = _
  simp only [map_add, lp.coeFn_add, Pi.add_apply, bareDomainOperator_repr, freeCorrection_repr,
    Complex.ofReal_add, add_mul]

/-- The inverse of (D+L_r) is (K_r) on the exact Fourier domain. -/
theorem cutoffGreen_isDomainInverse {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    IsDomainInverse (regularizedFree m τ hm hτ) (cutoffGreen m τ hm hτ) := by
  have hDomain (f : UnitTorusL2) : cutoffGreen m τ hm hτ f ∈ UnitTorusDomain := by
    rw [cutoffGreen_eq_bareGreen_comp hm hτ, ContinuousLinearMap.comp_apply]
    exact (bareGreen_isDomainInverse m hm).inDomain _
  refine ⟨hDomain, ?_, ?_⟩
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [regularizedFree_repr]
    change _ * (torusOperatorFourierBasis 1).repr (cutoffGreen m τ hm hτ f) k = _
    rw [cutoffGreen_repr, ← mul_assoc, mul_comm _ (cutoffGreenSymbol _ _ : ℂ),
      ← Complex.ofReal_add, ← Complex.ofReal_mul,
      cutoffGreenSymbol_mul_regularized hτ (massiveFrequency_pos hm k),
      Complex.ofReal_one, one_mul]
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [cutoffGreen_repr, regularizedFree_repr, ← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      cutoffGreenSymbol_mul_regularized hτ (massiveFrequency_pos hm k), Complex.ofReal_one, one_mul]

/-- The cutoff Green symbol has derivative (P_	au) in cutoff time. -/
theorem hasDerivAt_cutoffGreenSymbol {x τ : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ cutoffGreenSymbol t x) (freeHeatSymbol τ x) τ := by
  have h := (hasDerivAt_const τ (1 : ℝ)).sub (((hasDerivAt_id τ).neg.mul_const x).exp)
  convert h.div_const x using 1
  unfold freeHeatSymbol
  field_simp

/-- The correction derivative ( -L'_	au = K_	au^{-1} P_	au K_	au^{-1})
in each Fourier mode. -/
theorem hasDerivAt_correctionSymbol {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    HasDerivAt (fun t ↦ correctionSymbol t x)
      (-freeHeatSymbol τ x / (cutoffGreenSymbol τ x) ^ 2) τ := by
  have hd : Real.exp (τ * x) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hτ hx))).ne'
  have he : Real.exp (τ * x) ≠ 0 := (Real.exp_pos _).ne'
  have h := (hasDerivAt_const τ x).div
    (((hasDerivAt_id τ).mul_const x).exp.sub_const 1) hd
  have hDeriv : HasDerivAt (fun t ↦ correctionSymbol t x)
      (-(x * (Real.exp (τ * x) * x)) / (Real.exp (τ * x) - 1) ^ 2) τ := by
    simpa [correctionSymbol] using h
  convert hDeriv using 1
  unfold cutoffGreenSymbol freeHeatSymbol
  rw [neg_mul, Real.exp_neg]
  field_simp
  ring

theorem inv_time_le_regularizedSymbol {τ x : ℝ} (hτ : 0 < τ) (hx : 0 < x) :
    τ⁻¹ ≤ x + correctionSymbol τ x := by
  have hK := cutoffGreenSymbol_pos hτ hx
  have hInverse : (cutoffGreenSymbol τ x)⁻¹ = x + correctionSymbol τ x := by
    calc
      _ = (cutoffGreenSymbol τ x)⁻¹ * 1 := (mul_one _).symm
      _ = (cutoffGreenSymbol τ x)⁻¹ *
          (cutoffGreenSymbol τ x * (x + correctionSymbol τ x)) := by
        rw [cutoffGreenSymbol_mul_regularized hτ hx]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
  rw [← hInverse]
  exact inv_anti₀ hK (cutoffGreenSymbol_le_time hx)

/-- Quadratic-form estimate for the actual unbounded regularized free
generator on its common Fourier domain. -/
theorem regularizedFree_re_inner_ge {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (f : UnitTorusDomain) :
    τ⁻¹ * ‖(f : UnitTorusL2)‖ ^ 2 ≤
      (⟪(f : UnitTorusL2), regularizedFree m τ hm hτ f⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  let x := e (f : UnitTorusL2)
  let y := e (regularizedFree m τ hm hτ f)
  have hxy : ⟪(f : UnitTorusL2), regularizedFree m τ hm hτ f⟫_ℂ = ⟪x, y⟫_ℂ :=
    (e.inner_map_map _ _).symm
  have hxx : ‖(f : UnitTorusL2)‖ ^ 2 = (⟪x, x⟫_ℂ).re :=
    (congrArg (fun r : ℝ ↦ r ^ 2) (e.norm_map (f : UnitTorusL2)).symm).trans
      (norm_sq_eq_re_inner (𝕜 := ℂ) x)
  rw [hxy, hxx, lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hr (a b : ℓ²(Grid 4, ℂ)) :
      (∑' k : Grid 4, ⟪a k, b k⟫_ℂ).re = ∑' k, (⟪a k, b k⟫_ℂ).re :=
    Complex.reCLM.map_tsum (lp.summable_inner a b)
  rw [hr x x, hr x y, ← tsum_mul_left]
  have hs₁ := Complex.reCLM.summable (lp.summable_inner x x)
  have hs₂ := Complex.reCLM.summable (lp.summable_inner x y)
  refine (hs₁.mul_left τ⁻¹).tsum_le_tsum (fun k ↦ ?_) hs₂
  have hy : y k =
      ((massiveFrequency m k + correctionSymbol τ (massiveFrequency m k)) : ℂ) * x k :=
    regularizedFree_repr hm hτ f k
  rw [hy]
  change τ⁻¹ * (⟪x k, x k⟫_ℂ).re ≤
    (⟪x k, ((massiveFrequency m k + correctionSymbol τ (massiveFrequency m k)) : ℂ) •
      x k⟫_ℂ).re
  rw [inner_smul_right]
  have hCast : ⟪x k, x k⟫_ℂ = ((‖x k‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x k)).trans (Complex.ofReal_pow _ _).symm
  rw [hCast, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right
    (inv_time_le_regularizedSymbol hτ (massiveFrequency_pos hm k)) (sq_nonneg _)

end FixedMass
