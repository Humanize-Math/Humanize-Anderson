import PAM4D.Volume
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Connected.Clopen

/-!
# Positivity along a coupling path with a small numerical residual

A bounded right inverse follows from the numerical residual on the
operator domain. A nonnegative symmetric form with such an inverse has
a strictly positive lower bound. This suffices for continuation.
-/

open Filter Set
open scoped InnerProductSpace Topology

noncomputable section
namespace PAM4D

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

/-- A right parametrix with residual below one gives an actual right
inverse into the operator domain, with bounded inclusion into the ambient space. -/
theorem rightInverse_of_small_parametrix [CompleteSpace H]
    (A : D →ₗ[ℂ] H) (P : H →ₗ[ℂ] D) (Pb T : H →L[ℂ] H)
    (hPb : ∀ f, (P f : H) = Pb f) (hT : ∀ f, A (P f) = f + T f) (hSmall : ‖T‖ < 1) :
    ∃ (R : H →ₗ[ℂ] D) (Rb : H →L[ℂ] H), (∀ f, (R f : H) = Rb f) ∧ (∀ f, A (R f) = f) := by
  have hUnit : IsUnit (1 + T) := by
    simpa only [norm_neg, sub_neg_eq_add] using
      isUnit_one_sub_of_norm_lt_one (x := -T) (by rwa [norm_neg])
  obtain ⟨U, hU⟩ := hUnit
  let V : H →L[ℂ] H := ↑(U⁻¹)
  refine ⟨P.comp V.toLinearMap, Pb.comp V, fun f ↦ hPb (V f), fun f ↦ ?_⟩
  have h := congrArg (fun F : H →L[ℂ] H ↦ F f) U.mul_inv
  change (((U : H →L[ℂ] H) * V) f) = f at h
  rw [hU, ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at h
  exact (hT (V f)).trans h

/-- Quantitative lower form bound from positivity and an ambient-bounded
right inverse. Apply positivity to `f - t R f` with `t = 1/(‖Rb‖+1)`. -/
theorem form_lower_of_nonneg_rightInverse (A : D →ₗ[ℂ] H) (R : H →ₗ[ℂ] D) (Rb : H →L[ℂ] H)
    (hSym : ∀ x y : D, ⟪(x : H), A y⟫_ℂ = ⟪A x, (y : H)⟫_ℂ)
    (hR : ∀ f, (R f : H) = Rb f) (hInv : ∀ f, A (R f) = f)
    (hPos : ∀ f : D, 0 ≤ (⟪(f : H), A f⟫_ℂ).re) (f : D) :
    (‖Rb‖ + 1)⁻¹ * ‖(f : H)‖ ^ 2 ≤ (⟪(f : H), A f⟫_ℂ).re := by
  let t := (‖Rb‖ + 1)⁻¹
  let r := R (f : H)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htProd : t * ‖Rb‖ ≤ 1 := by
    dsimp [t]
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    linarith
  have hr : A r = (f : H) := hInv _
  have hNorm_r : ‖(r : H)‖ ≤ ‖Rb‖ * ‖(f : H)‖ := by
    change ‖(R (f : H) : H)‖ ≤ _
    rw [hR]
    exact Rb.le_opNorm _
  have hCross : (⟪(r : H), A f⟫_ℂ).re = ‖(f : H)‖ ^ 2 := by
    rw [hSym, hr]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f : H)).symm
  have hCross' : (⟪(f : H), A r⟫_ℂ).re = ‖(f : H)‖ ^ 2 := by
    rw [hr]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f : H)).symm
  have hDiag : (⟪(r : H), A r⟫_ℂ).re ≤ ‖Rb‖ * ‖(f : H)‖ ^ 2 := by
    rw [hr]
    calc
      _ ≤ ‖⟪(r : H), (f : H)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖(r : H)‖ * ‖(f : H)‖ := norm_inner_le_norm _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_right hNorm_r (norm_nonneg _)).trans_eq (by ring)
  have h := hPos (f - (t : ℂ) • r)
  simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
    inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
    hCross, hCross'] at h
  have hUpper := mul_le_mul_of_nonneg_left hDiag (sq_nonneg t)
  have hSmall := mul_le_mul_of_nonneg_right htProd (mul_nonneg ht (sq_nonneg ‖(f : H)‖))
  change t * ‖(f : H)‖ ^ 2 ≤ _
  nlinarith only [h, hUpper, hSmall]

/-- Continue the nonnegative form along the numerical coupling path.
Symmetry and an actual small residual suffice, including on an unbounded domain. -/
theorem continuous_positive_of_small_parametrix {S : Type*} [TopologicalSpace S] [PreconnectedSpace S]
    [CompleteSpace H] (s₀ : S) (A₀ : D →ₗ[ℂ] H) (V : S → H →L[ℂ] H) (hV : Continuous V)
    (P : S → H →ₗ[ℂ] D) (Pb T : S → H →L[ℂ] H)
    (hPb : ∀ s f, (P s f : H) = Pb s f)
    (hT : ∀ s f, A₀ (P s f) + V s (P s f) = f + T s f) (hSmall : ∀ s, ‖T s‖ < 1)
    (hSym : ∀ s (x y : D), ⟪(x : H), A₀ y + V s y⟫_ℂ = ⟪A₀ x + V s x, (y : H)⟫_ℂ)
    (hPos : ∀ f : D, 0 ≤ (⟪(f : H), A₀ f + V s₀ f⟫_ℂ).re) :
    ∀ s, ∃ c : ℝ, 0 < c ∧ ∀ f : D, c * ‖(f : H)‖ ^ 2 ≤ (⟪(f : H), A₀ f + V s f⟫_ℂ).re := by
  let A (s : S) : D →ₗ[ℂ] H := A₀ + (V s).toLinearMap.comp D.subtype
  let good := {s : S | ∀ f : D, 0 ≤ (⟪(f : H), A s f⟫_ℂ).re}
  have he (s : S) (f : D) : A s f = A₀ f + V s f := rfl
  have hLower (s : S) (hs : s ∈ good) :
      ∃ c : ℝ, 0 < c ∧ ∀ f : D, c * ‖(f : H)‖ ^ 2 ≤ (⟪(f : H), A s f⟫_ℂ).re := by
    obtain ⟨R,Rb,hR,hInv⟩ := rightInverse_of_small_parametrix (A s) (P s) (Pb s) (T s)
      (hPb s) (hT s) (hSmall s)
    exact ⟨(‖Rb‖ + 1)⁻¹, by positivity, form_lower_of_nonneg_rightInverse (A s) R Rb (hSym s) hR hInv hs⟩
  have hc : IsClosed good := by
    have hCont (f : D) : Continuous (fun s : S ↦ (⟪(f : H), A s f⟫_ℂ).re) := by
      simp only [he]
      exact Complex.continuous_re.comp (continuous_const.inner (continuous_const.add
        ((ContinuousLinearMap.apply ℂ H (f : H)).continuous.comp hV)))
    have hEq : good = ⋂ f : D, (fun s : S ↦ (⟪(f : H), A s f⟫_ℂ).re) ⁻¹' Ici 0 := by
      ext s
      simp [good]
    rw [hEq]
    exact isClosed_iInter fun f ↦ isClosed_Ici.preimage (hCont f)
  have ho : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨c,hc,hBound⟩ := hLower s hs
    have hNear : ∀ᶠ s' in 𝓝 s, ‖V s' - V s‖ < c := by
      have h := hV.continuousAt.eventually (Metric.ball_mem_nhds (V s) hc)
      simpa only [Metric.mem_ball, dist_eq_norm] using h
    filter_upwards [hNear] with w hw
    change ∀ f : D, 0 ≤ (⟪(f : H), A w f⟫_ℂ).re
    intro f
    have hIdentity : A s f - A w f = (V s - V w) (f : H) := by
      rw [he, he, ContinuousLinearMap.sub_apply]
      abel
    have hDifference : (⟪(f : H), A s f⟫_ℂ).re - (⟪(f : H), A w f⟫_ℂ).re ≤ c * ‖(f : H)‖ ^ 2 := by
      rw [← Complex.sub_re, ← inner_sub_right, hIdentity]
      calc
        _ ≤ ‖⟪(f : H), (V s - V w) (f : H)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖(f : H)‖ * (‖V s - V w‖ * ‖(f : H)‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((V s - V w).le_opNorm _) (norm_nonneg _))
        _ ≤ _ := by
          rw [norm_sub_rev (V s) (V w)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _))
            (norm_nonneg _)).trans_eq (by ring)
    linarith only [hDifference, hBound f]
  have hg : good = univ := (show IsClopen good from ⟨hc, ho⟩).eq_univ ⟨s₀, hPos⟩
  intro s
  exact hLower s (by rw [hg]; trivial)

end PAM4D
