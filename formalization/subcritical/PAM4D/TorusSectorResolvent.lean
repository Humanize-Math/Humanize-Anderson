import PAM4D.TorusParametrixTransfer
import PAM4D.TorusMassCentering

/-!
# Physical torus Green operator on the parabolic mass sector
-/

open Function MeasureTheory Submodule Set
open scoped ContinuousMap Topology

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "Op" => PhysicalTorusOperator L
local notation "H" => PhysicalTorusL2 L

omit [Fact (0 < L)] in
theorem torusFreeDenominator_angled_lower {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 ≤ u.re) (k : Grid 4) :
    (m * u).re ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖ := by
  let a := squareSum (periodicFrequency L k)
  have hr : (0 : ℝ) ≤ a * u.re := mul_nonneg (squareSum_nonneg _) huRe
  calc
    (m * u).re ≤ ((m + (a : ℂ)) * u).re := by
      rw [add_mul, Complex.add_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact le_add_of_nonneg_right hr
    _ ≤ ‖(m + (a : ℂ)) * u‖ := Complex.re_le_norm _
    _ = _ := by rw [norm_mul, hu, mul_one]

/-- Fourier resolvent with a positive lower bound on the denominators. -/
def torusSectorResolvent (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) : Op :=
  torusFourierMultiplier (torusFreeResolventSymbol L m) (inv_nonneg.mpr hb.le)
    (fun k ↦ by rw [torusFreeResolventSymbol, norm_inv]; exact inv_anti₀ hb (h k))

theorem torusSectorResolvent_repr (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (f : H) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (torusSectorResolvent m hb h f) k =
      torusFreeResolventSymbol L m k * (torusOperatorFourierBasis L).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem torusSectorResolvent_norm_le (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) :
    ‖torusSectorResolvent m hb h‖ ≤ b⁻¹ := torusFourierMultiplier_norm_le _ _ _

theorem torusSectorResolvent_eq_free (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) (hm : 0 < m.re) :
    torusSectorResolvent m hb h = torusFreeResolvent m hm := by
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  rw [torusSectorResolvent_repr, torusFreeResolvent_repr]

omit [Fact (0 < L)] in
private theorem torusSectorResolvent_denominator_ne_zero (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) (k : Grid 4) :
    m + (squareSum (periodicFrequency L k) : ℂ) ≠ 0 :=
  norm_pos_iff.mp (hb.trans_le (h k))

theorem torusSectorResolvent_in_domain (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) (f : H) :
    torusSectorResolvent m hb h f ∈ torusFreeDomain L := by
  refine ⟨f - (m - 1) • torusSectorResolvent m hb h f, ?_⟩
  change torusFreeResolvent 1 (by simp) _ = _
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [torusFreeResolvent_repr, map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, torusSectorResolvent_repr, torusFreeResolventSymbol]
  have hOne : (1 : ℂ) + (squareSum (periodicFrequency L k) : ℂ) ≠ 0 := by
    have hPos : 0 < ((1 : ℂ) + (squareSum (periodicFrequency L k) : ℂ)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      linarith [squareSum_nonneg (periodicFrequency L k)]
    exact fun h0 ↦ hPos.ne' (congrArg Complex.re h0)
  field_simp [hOne, torusSectorResolvent_denominator_ne_zero m hb h k]
  ring

def torusSectorResolventDomain (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) :
    H →ₗ[ℂ] torusFreeDomain L :=
  (torusSectorResolvent m hb h).toLinearMap.codRestrict _ (torusSectorResolvent_in_domain m hb h)

@[simp] theorem torusSectorResolventDomain_coe (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) (f : H) :
    (torusSectorResolventDomain m hb h f : H) = torusSectorResolvent m hb h f := rfl

theorem torusFreeGenerator_sectorResolvent (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) (f : H) :
    torusFreeGenerator L (torusSectorResolventDomain m hb h f) +
      (m - 1) • torusSectorResolvent m hb h f = f := by
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, torusFreeGenerator_repr, torusSectorResolventDomain_coe,
    torusSectorResolvent_repr, torusFreeResolventSymbol]
  field_simp [torusSectorResolvent_denominator_ne_zero m hb h k]
  ring

theorem torusSectorResolvent_mode (m : ℂ) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖) (k : Grid 4) :
    torusSectorResolvent m hb h (torusOperatorMode L k) =
      torusFreeResolventSymbol L m k • torusOperatorMode L k := by
  apply (torusOperatorFourierBasis L).repr.injective
  ext j
  rw [torusSectorResolvent_repr, map_smul]
  change _ = _ 
  rw [lp.coeFn_smul]
  classical
  rw [← torusOperatorFourierBasis_apply, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  split_ifs with hj
  · subst j; simp
  · simp [Pi.single_apply, hj, Ne.symm hj]

theorem torusContinuousToL2_sectorResolvent {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (hmu : 0 < (m * u).re) {b : ℝ} (hb : 0 < b)
    (h : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (f : C(PAMTorus L, ℂ)) :
    torusContinuousToL2 (angledConvolutionResolvent4 L hu huRe m hmu f) =
      torusSectorResolvent m hb h (torusContinuousToL2 f) := by
  have hd : Dense (span ℂ (range (torusFourierMonomial (L := L))) : Set C(PAMTorus L, ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, torusFourierMonomial_dense]
    rfl
  have he : torusContinuousToL2.comp (angledConvolutionResolvent4 L hu huRe m hmu) =
      (torusSectorResolvent m hb h).comp torusContinuousToL2 := by
    apply ContinuousLinearMap.ext_on hd
    rintro - ⟨k, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, angledConvolutionResolvent4_monomial, map_smul]
    rw [show torusContinuousToL2 (torusFourierMonomial (L := L) k) = _ from torusOperatorMode_toLp k,
      map_smul, torusSectorResolvent_mode, smul_comm]
  exact DFunLike.congr_fun he f

theorem torusSectorResolvent_sub (m n : ℂ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (hn : ∀ k : Grid 4, c ≤ ‖n + (squareSum (periodicFrequency L k) : ℂ)‖) :
    torusSectorResolvent m hb hm - torusSectorResolvent n hc hn =
      (n - m) • (torusSectorResolvent m hb hm * torusSectorResolvent n hc hn) := by
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
    map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    torusSectorResolvent_repr, torusFreeResolventSymbol]
  field_simp [torusSectorResolvent_denominator_ne_zero m hb hm k,
    torusSectorResolvent_denominator_ne_zero n hc hn k]
  ring

/-- Local operator-norm continuity of the sector Green resolvent. -/
theorem torusSectorResolvent_sub_norm_le (m n : ℂ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ k : Grid 4, b ≤ ‖m + (squareSum (periodicFrequency L k) : ℂ)‖)
    (hn : ∀ k : Grid 4, c ≤ ‖n + (squareSum (periodicFrequency L k) : ℂ)‖) :
    ‖torusSectorResolvent m hb hm - torusSectorResolvent n hc hn‖ ≤ ‖m - n‖ * b⁻¹ * c⁻¹ := by
  rw [torusSectorResolvent_sub m n hb hc hm hn, norm_sub_rev m n, mul_assoc]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul (torusSectorResolvent_norm_le m hb hm)
    (torusSectorResolvent_norm_le n hc hn) (norm_nonneg _) (inv_nonneg.mpr hb.le))

theorem torusInversionLineResolvent_lower (τ : ℝ) : 0 < angularTimeBracket τ / 2 :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)

/-- The uniformly bounded Green operator on the full contour ball. -/
def torusInversionLineResolvent (m : ℂ) (τ : ℝ)
    (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2) : Op :=
  torusSectorResolvent m (b := angularTimeBracket τ / 2)
    (torusInversionLineResolvent_lower τ)
    (fun k ↦ parabolicLine_denominator_lower (squareSum_nonneg (periodicFrequency L k)) hm)

theorem torusInversionLineResolvent_norm_le (m : ℂ) (τ : ℝ)
    (hm : ‖m - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2) :
    ‖torusInversionLineResolvent (L := L) m τ hm‖ ≤ 2 * angularTimeInvBracket τ := by
  have h := torusSectorResolvent_norm_le (L := L) m (torusInversionLineResolvent_lower τ)
    (fun k ↦ parabolicLine_denominator_lower (squareSum_nonneg (periodicFrequency L k)) hm)
  have h' : (angularTimeBracket τ / 2)⁻¹ = 2 * angularTimeInvBracket τ := by
    rw [inv_div, angularTimeInvBracket, div_eq_mul_inv]
  simpa only [torusInversionLineResolvent, h'] using h

theorem torusInversionLineResolvent_continuous {m : ℝ → ℂ} (hm : Continuous m)
    (hLine : ∀ τ, ‖m τ - (1 + parabolicLaplaceLine τ)‖ ≤ angularTimeBracket τ / 2) :
    Continuous (fun τ ↦ torusInversionLineResolvent (L := L) (m τ) τ (hLine τ)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hBound (σ : ℝ) : (angularTimeBracket σ / 2)⁻¹ ≤ 2 := by
    have h : 1 ≤ angularTimeBracket σ := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg σ])
    rw [inv_div]
    exact (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by linarith)
  have hh (σ : ℝ) : ‖torusInversionLineResolvent (L := L) (m σ) σ (hLine σ) -
        torusInversionLineResolvent (m τ) τ (hLine τ)‖ ≤ ‖m σ - m τ‖ * 4 := by
    have h := torusSectorResolvent_sub_norm_le (L := L) (m σ) (m τ)
      (torusInversionLineResolvent_lower σ) (torusInversionLineResolvent_lower τ)
      (fun k ↦ parabolicLine_denominator_lower (squareSum_nonneg (periodicFrequency L k)) (hLine σ))
      (fun k ↦ parabolicLine_denominator_lower (squareSum_nonneg (periodicFrequency L k)) (hLine τ))
    refine h.trans ?_
    rw [mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hBound σ) (hBound τ)
      (inv_nonneg.mpr (torusInversionLineResolvent_lower τ).le) (by norm_num)) (norm_nonneg _)
  have ht : Filter.Tendsto (fun σ ↦ ‖m σ - m τ‖ * 4) (𝓝 τ) (𝓝 0) := by
    have hm' : Filter.Tendsto m (𝓝 τ) (𝓝 (m τ)) := hm.continuousAt
    have hc : Filter.Tendsto (fun _ : ℝ ↦ m τ) (𝓝 τ) (𝓝 (m τ)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero, zero_mul] using (hm'.sub hc).norm.mul_const 4
  exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hh) ht

end PAM4D
