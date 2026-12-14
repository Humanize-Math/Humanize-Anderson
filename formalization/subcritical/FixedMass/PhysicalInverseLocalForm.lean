import FixedMass.PhysicalInverseLocal

/-! Coercive form duality for annular cutoffs in the local comparison. -/

open Filter PAM4D Submodule
open scoped ComplexConjugate InnerProductSpace Topology

noncomputable section
namespace FixedMass

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {E : Submodule ℂ H}

/-- Quadratic norm of a positive shifted physical form on the common domain. -/
def shiftedFormNorm (A : E →ₗ[ℂ] H) (u : E) : ℝ :=
  Real.sqrt (⟪(u : H),A u⟫_ℂ).re

theorem shiftedFormNorm_nonneg (A : E →ₗ[ℂ] H) (u : E) :
    0 ≤ shiftedFormNorm A u := Real.sqrt_nonneg _

theorem norm_le_shiftedFormNorm (A : E →ₗ[ℂ] H)
    (hPos : ∀ u : E, ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),A u⟫_ℂ).re) (u : E) :
    ‖(u : H)‖ ≤ shiftedFormNorm A u := by
  have h := Real.sqrt_le_sqrt (hPos u)
  rwa [Real.sqrt_sq (norm_nonneg _)] at h

/-- Cauchy–Schwarz for a coercive form, applied directly on its domain. -/
theorem shiftedForm_cauchy_schwarz (A : E →ₗ[ℂ] H)
    (hSym : ∀ u v : E, ⟪A u,(v : H)⟫_ℂ = ⟪(u : H),A v⟫_ℂ)
    (hPos : ∀ u : E, ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),A u⟫_ℂ).re) (u v : E) :
    ‖⟪(u : H),A v⟫_ℂ‖ ≤ shiftedFormNorm A u * shiftedFormNorm A v := by
  by_cases hv : v = 0
  · simp [hv, shiftedFormNorm]
  let a := (⟪(u : H),A u⟫_ℂ).re
  let b := (⟪(v : H),A v⟫_ℂ).re
  let q := ⟪(u : H),A v⟫_ℂ
  have ha : 0 ≤ a := (sq_nonneg _).trans (hPos u)
  have hb : 0 < b := (sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv))).trans_le (hPos v)
  have hq : ⟪(v : H),A u⟫_ℂ = conj q :=
    (hSym v u).symm.trans (inner_conj_symm (𝕜 := ℂ) (A v) (u : H)).symm
  let w : E := (b : ℂ) • u - conj q • v
  have hW : 0 ≤ (⟪(w : H),A w⟫_ℂ).re := (sq_nonneg _).trans (hPos w)
  have hRe : (⟪(w : H),A w⟫_ℂ).re = b * (a * b - ‖q‖ ^ 2) := by
    simp only [w, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.conj_conj, hq,
      show ⟪(u : H),A v⟫_ℂ = q from rfl, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    dsimp only [a, b]
    ring
  rw [hRe] at hW
  have hSq : ‖q‖ ^ 2 ≤ a * b := sub_nonneg.mp (nonneg_of_mul_nonneg_right hW hb)
  change ‖q‖ ≤ Real.sqrt a * Real.sqrt b
  rw [← Real.sqrt_mul ha]
  exact (Real.le_sqrt (norm_nonneg _) (mul_nonneg ha hb.le)).2 hSq

/-- The first-order commutator can be evaluated by the two polarized
forms after replacing both arguments by their annular cutoffs. -/
theorem norm_shiftedForm_commutator_le (A : E →ₗ[ℂ] H)
    (hSym : ∀ u v : E, ⟪A u,(v : H)⟫_ℂ = ⟪(u : H),A v⟫_ℂ)
    (hPos : ∀ u : E, ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),A u⟫_ℂ).re)
    (χ : H →L[ℂ] H) (hχ : ∀ u v, ⟪χ u,v⟫_ℂ = ⟪u,χ v⟫_ℂ)
    (u v χu χv : E) (_hu : (χu : H) = χ (u : H)) (hv : (χv : H) = χ (v : H))
    {C : ℝ} (hχu : shiftedFormNorm A χu ≤ C * shiftedFormNorm A u)
    (hχv : shiftedFormNorm A χv ≤ C * shiftedFormNorm A v) :
    ‖⟪(v : H),A χu - χ (A u)⟫_ℂ‖ ≤
      2 * C * shiftedFormNorm A v * shiftedFormNorm A u := by
  rw [inner_sub_right, ← hχ (v : H) (A u), ← hv]
  calc
    _ ≤ ‖⟪(v : H),A χu⟫_ℂ‖ + ‖⟪(χv : H),A u⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ shiftedFormNorm A v * shiftedFormNorm A χu +
        shiftedFormNorm A χv * shiftedFormNorm A u :=
      add_le_add (shiftedForm_cauchy_schwarz A hSym hPos v χu)
        (shiftedForm_cauchy_schwarz A hSym hPos χv u)
    _ ≤ shiftedFormNorm A v * (C * shiftedFormNorm A u) +
        (C * shiftedFormNorm A v) * shiftedFormNorm A u :=
      add_le_add (mul_le_mul_of_nonneg_left hχu (shiftedFormNorm_nonneg _ _))
        (mul_le_mul_of_nonneg_right hχv (shiftedFormNorm_nonneg _ _))
    _ = _ := by ring

/-- The real localization identity for a self-adjoint multiplier preserving
the form domain. Only its double commutator with the differential part
can contribute a localization error. -/
theorem re_shiftedForm_double_commutator (A : E →ₗ[ℂ] H)
    (hSym : ∀ u v : E, ⟪A u,(v : H)⟫_ℂ = ⟪(u : H),A v⟫_ℂ)
    (ζ : H →L[ℂ] H) (hζ : ∀ u v, ⟪ζ u,v⟫_ℂ = ⟪u,ζ v⟫_ℂ)
    (e : E →ₗ[ℂ] E) (he : ∀ v, (e v : H) = ζ (v : H)) (u : E) :
    (⟪(e u : H),A (e u)⟫_ℂ).re =
      (⟪(e (e u) : H),A u⟫_ℂ).re -
        (⟪(u : H),A (e (e u)) - (ζ (A (e u)) + ζ (A (e u))) + ζ (ζ (A u))⟫_ℂ).re / 2 := by
  have hFirst : ⟪(u : H),A (e (e u))⟫_ℂ = conj ⟪(e (e u) : H),A u⟫_ℂ :=
    (hSym u (e (e u))).symm.trans (inner_conj_symm (𝕜 := ℂ) (A u) (e (e u) : H)).symm
  have hMid : ⟪(u : H),ζ (A (e u))⟫_ℂ = ⟪(e u : H),A (e u)⟫_ℂ := by
    rw [← hζ (u : H) (A (e u)), he]
  have hLast : ⟪(u : H),ζ (ζ (A u))⟫_ℂ = ⟪(e (e u) : H),A u⟫_ℂ := by
    rw [← hζ (u : H) (ζ (A u)), ← hζ (ζ (u : H)) (A u)]
    simp only [he]
  simp only [inner_add_right, inner_sub_right, hFirst, hMid, hLast,
    Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

/-- The source and differential commutator together give the local dual
bound in the coercive form norm of the cutoff test. -/
theorem norm_localized_residual_dual_le (A : E →ₗ[ℂ] H)
    (hSym : ∀ u v : E, ⟪A u,(v : H)⟫_ℂ = ⟪(u : H),A v⟫_ℂ)
    (hPos : ∀ u : E, ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),A u⟫_ℂ).re)
    (χ : H →L[ℂ] H) (hχ : ∀ u v, ⟪χ u,v⟫_ℂ = ⟪u,χ v⟫_ℂ)
    (u v χu χv : E) (hu : (χu : H) = χ (u : H)) (hv : (χv : H) = χ (v : H))
    (test source commutator : H)
    (hSource : ⟪test,source⟫_ℂ = ⟪(v : H),source⟫_ℂ)
    (hComm : ⟪test,commutator⟫_ℂ = ⟪(v : H),A χu - χ (A u)⟫_ℂ)
    {N C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hSourceNorm : ‖source‖ ≤ N)
    (hLocalU : shiftedFormNorm A u ≤ C₂ * N)
    (hχu : shiftedFormNorm A χu ≤ C₁ * shiftedFormNorm A u)
    (hχv : shiftedFormNorm A χv ≤ C₁ * shiftedFormNorm A v) :
    ‖⟪test,source - commutator⟫_ℂ‖ ≤
      (1 + 2 * C₁ * C₂) * N * shiftedFormNorm A v := by
  have hMain := norm_shiftedForm_commutator_le A hSym hPos χ hχ u v χu χv hu hv hχu hχv
  have hSourceBound := (norm_inner_le_norm (𝕜 := ℂ) (v : H) source).trans
    (mul_le_mul (norm_le_shiftedFormNorm A hPos v) hSourceNorm (norm_nonneg _)
      (shiftedFormNorm_nonneg A v))
  rw [inner_sub_right, hSource, hComm]
  calc
    _ ≤ ‖⟪(v : H),source⟫_ℂ‖ + ‖⟪(v : H),A χu - χ (A u)⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ shiftedFormNorm A v * N + 2 * C₁ * shiftedFormNorm A v * shiftedFormNorm A u :=
      add_le_add hSourceBound hMain
    _ ≤ shiftedFormNorm A v * N + 2 * C₁ * shiftedFormNorm A v * (C₂ * N) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hLocalU
        (mul_nonneg (mul_nonneg zero_le_two hC₁) (shiftedFormNorm_nonneg A v))) _
    _ = _ := by ring

/-- In the real localized energy identity the imaginary part of the
operator disappears when the cutoff commutes with the damping. -/
theorem shiftedFormNorm_sq_le_localized_residual (A : E →ₗ[ℂ] H)
    (hSym : ∀ u v : E, ⟪A u,(v : H)⟫_ℂ = ⟪(u : H),A v⟫_ℂ)
    (hPos : ∀ u : E, ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),A u⟫_ℂ).re)
    (ζ Q M : H →L[ℂ] H)
    (hζ : ∀ u v, ⟪ζ u,v⟫_ℂ = ⟪u,ζ v⟫_ℂ)
    (hQ : ∀ u v, ⟪Q u,v⟫_ℂ = ⟪u,Q v⟫_ℂ)
    (hComm : ∀ u, ζ (Q u) = Q (ζ u))
    (e : E →ₗ[ℂ] E) (he : ∀ v, (e v : H) = ζ (v : H)) (u : E)
    {α K : ℝ} (hα : 0 ≤ α) (p : H)
    (hEquation : A u = p + (α : ℂ) • (u : H) + Complex.I • Q (u : H))
    (hSource : ⟪(e (e u) : H),p⟫_ℂ = ⟪(u : H),p⟫_ℂ)
    (hLocal : ‖ζ (u : H)‖ ≤ ‖M (u : H)‖)
    (hError : -(⟪(u : H),A (e (e u)) - (ζ (A (e u)) + ζ (A (e u))) +
          ζ (ζ (A u))⟫_ℂ).re / 2 ≤ K * ‖M (u : H)‖ ^ 2) :
    shiftedFormNorm A (e u) ^ 2 ≤ ‖⟪(u : H),p⟫_ℂ‖ + (α + K) * ‖M (u : H)‖ ^ 2 := by
  have hShift : ⟪(e (e u) : H),(u : H)⟫_ℂ = ⟪ζ (u : H),ζ (u : H)⟫_ℂ := by
    rw [he, hζ, he]
  have hDamp : ⟪(e (e u) : H),Q (u : H)⟫_ℂ = ⟪ζ (u : H),Q (ζ (u : H))⟫_ℂ := by
    rw [he, hζ, he, hComm]
  have hIm : (⟪ζ (u : H),Q (ζ (u : H))⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.1
    ((inner_conj_symm (𝕜 := ℂ) (Q (ζ (u : H))) (ζ (u : H))).trans (hQ _ _))
  have hRe : (⟪(e (e u) : H),A u⟫_ℂ).re =
      (⟪(u : H),p⟫_ℂ).re + α * ‖ζ (u : H)‖ ^ 2 := by
    rw [hEquation]
    simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re,
      hSource, hShift, hDamp, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      hIm, mul_zero, zero_mul, sub_zero, add_zero]
    have hSelf : (⟪ζ (u : H),ζ (u : H)⟫_ℂ).re = ‖ζ (u : H)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hSelf]
  rw [shiftedFormNorm, Real.sq_sqrt ((sq_nonneg _).trans (hPos (e u))),
    re_shiftedForm_double_commutator A hSym ζ hζ e he u, hRe]
  have hBoundLocal := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hLocal 2) hα
  rw [neg_div] at hError
  have hBound := add_le_add (add_le_add (Complex.re_le_norm (⟪(u : H),p⟫_ℂ)) hBoundLocal) hError
  calc
    _ ≤ (‖⟪(u : H),p⟫_ℂ‖ + α * ‖M (u : H)‖ ^ 2) + K * ‖M (u : H)‖ ^ 2 := by
      simpa only [sub_eq_add_neg] using hBound
    _ = _ := by ring

/-- The IMS upper bound for a partition controls each localized form
norm uniformly in the size of the potential. -/
theorem shiftedFormNorm_cutoff_le_of_partition (A : E →ₗ[ℂ] H)
    (hPos : ∀ u : E, ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),A u⟫_ℂ).re)
    (u u₁ u₂ : E) {K : ℝ} (hK : 0 ≤ K)
    (hPartition : (⟪(u₁ : H),A u₁⟫_ℂ).re + (⟪(u₂ : H),A u₂⟫_ℂ).re ≤
      (⟪(u : H),A u⟫_ℂ).re + K * ‖(u : H)‖ ^ 2) :
    shiftedFormNorm A u₁ ≤ Real.sqrt (1 + K) * shiftedFormNorm A u := by
  have hSecond : 0 ≤ (⟪(u₂ : H),A u₂⟫_ℂ).re := (sq_nonneg _).trans (hPos u₂)
  have hMain : (⟪(u₁ : H),A u₁⟫_ℂ).re ≤ (1 + K) * (⟪(u : H),A u⟫_ℂ).re := calc
    _ ≤ (⟪(u₁ : H),A u₁⟫_ℂ).re + (⟪(u₂ : H),A u₂⟫_ℂ).re :=
      le_add_of_nonneg_right hSecond
    _ ≤ (⟪(u : H),A u⟫_ℂ).re + K * ‖(u : H)‖ ^ 2 := hPartition
    _ ≤ (⟪(u : H),A u⟫_ℂ).re + K * (⟪(u : H),A u⟫_ℂ).re :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hPos u) hK) _
    _ = _ := by ring
  rw [shiftedFormNorm, shiftedFormNorm, ← Real.sqrt_mul (by positivity : 0 ≤ 1 + K)]
  exact Real.sqrt_le_sqrt hMain

/-- Polarization with an arbitrary positive scaling for a symmetric
bilinear form on real probes, as in v9, §10.1. -/
theorem norm_localized_bilinear_le_scaled
    {U F : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : U →ₗ[ℝ] U →ₗ[ℝ] ℂ) (L : U →ₗ[ℝ] F)
    {C : ℝ} (hSym : ∀ u v, B u v = B v u)
    (hQuad : ∀ u, ‖B u u‖ ≤ C * ‖L u‖ ^ 2)
    (u v : U) {a : ℝ} (ha : 0 < a) :
    ‖B u v‖ ≤ (C / 2) * (a⁻¹ * ‖L u‖ ^ 2 + a * ‖L v‖ ^ 2) := by
  have hPol : B (u + a • v) (u + a • v) - B (u - a • v) (u - a • v) =
      (4 * a) • B u v := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, hSym v u]
    module
  have hPar : ‖L (u + a • v)‖ ^ 2 + ‖L (u - a • v)‖ ^ 2 =
      2 * (‖L u‖ ^ 2 + a ^ 2 * ‖L v‖ ^ 2) := by
    rw [map_add, map_sub, map_smul, norm_add_sq_real, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg ha.le]
    ring
  have ha4 : 0 < 4 * a := by positivity
  apply le_of_mul_le_mul_left _ ha4
  calc
    _ = ‖(4 * a) • B u v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ha4.le]
    _ ≤ C * ‖L (u + a • v)‖ ^ 2 + C * ‖L (u - a • v)‖ ^ 2 := by
      rw [← hPol]
      exact (norm_sub_le _ _).trans (add_le_add (hQuad _) (hQuad _))
    _ = C * (2 * (‖L u‖ ^ 2 + a ^ 2 * ‖L v‖ ^ 2)) := by
      rw [← mul_add, hPar]
    _ = _ := by
      field_simp [ha.ne']
      ring

/-- The optimized local estimate, including probes with zero local
seminorm. -/
theorem norm_localized_bilinear_le
    {U F : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (B : U →ₗ[ℝ] U →ₗ[ℝ] ℂ) (L : U →ₗ[ℝ] F)
    {C : ℝ} (hC : 0 ≤ C) (hSym : ∀ u v, B u v = B v u)
    (hQuad : ∀ u, ‖B u u‖ ≤ C * ‖L u‖ ^ 2) (u v : U) :
    ‖B u v‖ ≤ C * ‖L u‖ * ‖L v‖ := by
  have hApprox (δ : ℝ) (hδ : 0 < δ) :
      ‖B u v‖ ≤ C * (‖L u‖ + δ) * (‖L v‖ + δ) := by
    let b := ‖L u‖ + δ
    let c := ‖L v‖ + δ
    have hb : 0 < b := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
    have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
    let a := b / c
    have ha : 0 < a := div_pos hb hc
    have hb' : ‖L u‖ ≤ b := le_add_of_nonneg_right hδ.le
    have hc' : ‖L v‖ ≤ c := le_add_of_nonneg_right hδ.le
    calc
      _ ≤ C / 2 * (a⁻¹ * ‖L u‖ ^ 2 + a * ‖L v‖ ^ 2) :=
        norm_localized_bilinear_le_scaled B L hSym hQuad u v ha
      _ ≤ C / 2 * (a⁻¹ * b ^ 2 + a * c ^ 2) := by
        gcongr
      _ = C * b * c := by
        dsimp only [a]
        field_simp [hb.ne', hc.ne']
        ring
  have hCont : Continuous (fun δ : ℝ => C * (‖L u‖ + δ) * (‖L v‖ + δ)) := by
    fun_prop
  have hLimit : Tendsto (fun δ : ℝ => C * (‖L u‖ + δ) * (‖L v‖ + δ)) (𝓝[>] 0)
      (𝓝 (C * ‖L u‖ * ‖L v‖)) := by
    have hCont0 := (hCont.continuousAt (x := (0 : ℝ))).tendsto
    have h0 := hCont0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [add_zero] using h0
  apply ge_of_tendsto hLimit
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hApprox δ hδ

end FixedMass
