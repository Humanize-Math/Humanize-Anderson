import FixedMass.PhysicalInverseLocalGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Normalization of finite smooth cutoff families to square partitions. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private theorem norm_normalized_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have hu₀ : 0 < ‖u‖ := zero_lt_one.trans_le hu
  have hv₀ : 0 < ‖v‖ := zero_lt_one.trans_le hv
  have hI : ‖(‖u‖⁻¹ - ‖v‖⁻¹ : ℝ)‖ * ‖v‖ = ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
    rw [Real.norm_eq_abs, show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) from by
      field_simp [hu₀.ne', hv₀.ne']]
    rw [abs_div, abs_of_pos (mul_pos hu₀ hv₀)]
    field_simp [hu₀.ne', hv₀.ne'] <;> ring
  have hInv : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  calc
    _ = ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by rw [smul_sub, sub_smul]; congr 1; abel
    _ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
      rw [norm_smul, norm_smul, hI, Real.norm_of_nonneg (inv_nonneg.mpr hu₀.le)]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u‖⁻¹ * ‖u - v‖ := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hu₀.le)
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    _ ≤ 2 * ‖u - v‖ := by
      have h := mul_le_mul_of_nonneg_right hInv (norm_nonneg (u - v))
      linarith only [h]

private def screeningCutoffSquareRoot {J : Type*} [Fintype J] (φ : J → C(UnitTorus, ℂ)) (x : UnitTorus) : ℝ :=
  Real.sqrt (∑ j, ((φ j x).re) ^ 2)

private theorem screeningCutoffSquareRoot_pos {J : Type*} [Fintype J]
    (φ : J → C(UnitTorus, ℂ)) (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2) (x : UnitTorus) :
    1 ≤ screeningCutoffSquareRoot φ x := by
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hCover x)

def normalizedScreeningCutoff {J : Type*} [Fintype J] (φ : J → C(UnitTorus, ℂ))
    (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2) (j : J) : C(UnitTorus, ℂ) :=
  ⟨fun x => φ j x / (screeningCutoffSquareRoot φ x : ℂ),
    (φ j).continuous.div (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      (continuous_finset_sum _ (fun k _ => (Complex.continuous_re.comp (φ k).continuous).pow 2))))
      (fun x => Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (screeningCutoffSquareRoot_pos φ hCover x)).ne')⟩

theorem normalizedScreeningCutoff_support {J : Type*} [Fintype J] (φ : J → C(UnitTorus, ℂ))
    (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2) (j : J) :
    tsupport (normalizedScreeningCutoff φ hCover j : UnitTorus → ℂ) ⊆ tsupport (φ j : UnitTorus → ℂ) := by
  apply closure_mono
  intro x hx
  intro h
  exact hx (show φ j x / (screeningCutoffSquareRoot φ x : ℂ) = 0 by rw [h, zero_div])

theorem normalizedScreeningCutoff_real {J : Type*} [Fintype J] (φ : J → C(UnitTorus, ℂ))
    (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2)
    (hReal : ∀ j x, (↑((φ j x).re) : ℂ) = φ j x) (j : J) (x : UnitTorus) :
    conj (normalizedScreeningCutoff φ hCover j x) = normalizedScreeningCutoff φ hCover j x := by
  change conj (φ j x / (screeningCutoffSquareRoot φ x : ℂ)) = _
  rw [← hReal j x, ← Complex.ofReal_div, Complex.conj_ofReal, Complex.ofReal_div, hReal]
  rfl

theorem normalizedScreeningCutoff_square_sum {J : Type*} [Fintype J] (φ : J → C(UnitTorus, ℂ))
    (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2)
    (hReal : ∀ j x, (↑((φ j x).re) : ℂ) = φ j x) (x : UnitTorus) :
    ∑ j, normalizedScreeningCutoff φ hCover j x ^ 2 = 1 := by
  let d := screeningCutoffSquareRoot φ x
  have hd : d ≠ 0 := (zero_lt_one.trans_le (screeningCutoffSquareRoot_pos φ hCover x)).ne'
  have hSquare : d ^ 2 = ∑ j, ((φ j x).re) ^ 2 := Real.sq_sqrt (zero_le_one.trans (hCover x))
  calc
    _ = (∑ j, (φ j x) ^ 2) / ((d : ℂ) ^ 2) := by
      simp only [normalizedScreeningCutoff, ContinuousMap.coe_mk, div_pow, Finset.sum_div, d]
    _ = (d : ℂ) ^ 2 / ((d : ℂ) ^ 2) := by
      congr 1
      rw [← Complex.ofReal_pow, hSquare, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.ofReal_pow, hReal]
    _ = _ := div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd))

theorem normalizedScreeningCutoff_smooth {J : Type*} [Fintype J] (φ : J → C(UnitTorus, ℂ))
    (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2)
    (hφ : ∀ j, ContDiff ℝ ∞ (fun x => φ j (torusProjection4 1 x))) (j : J) :
    ContDiff ℝ ∞ (fun x => normalizedScreeningCutoff φ hCover j (torusProjection4 1 x)) := by
  have hSq : ContDiff ℝ ∞ (fun x => ∑ i, ((φ i (torusProjection4 1 x)).re) ^ 2) :=
    ContDiff.sum fun i _ => (Complex.reCLM.contDiff.comp (hφ i)).pow 2
  have hRoot : ContDiff ℝ ∞ (fun x => screeningCutoffSquareRoot φ (torusProjection4 1 x)) :=
    hSq.sqrt (fun x => (zero_lt_one.trans_le (hCover (torusProjection4 1 x))).ne')
  have hInv : ContDiff ℝ ∞ (fun x => (screeningCutoffSquareRoot φ (torusProjection4 1 x))⁻¹) :=
    hRoot.inv (fun x => (zero_lt_one.trans_le (screeningCutoffSquareRoot_pos φ hCover (torusProjection4 1 x))).ne')
  simpa only [normalizedScreeningCutoff, ContinuousMap.coe_mk, Complex.real_smul, Complex.ofReal_inv,
    div_eq_mul_inv, mul_comm] using hInv.smul (hφ j)

private theorem euclidean_norm_sq_eq {J : Type*} [Fintype J] (z : EuclideanSpace ℂ J) :
    ‖z‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem normalizedScreeningCutoff_square_variation {J : Type*} [Fintype J]
    (φ : J → C(UnitTorus, ℂ)) (hCover : ∀ x : UnitTorus, 1 ≤ ∑ j, ((φ j x).re) ^ 2)
    (hReal : ∀ j x, (↑((φ j x).re) : ℂ) = φ j x) (x y : UnitTorus) :
    ∑ j, ‖normalizedScreeningCutoff φ hCover j x - normalizedScreeningCutoff φ hCover j y‖ ^ 2 ≤
      4 * ∑ j, ‖φ j x - φ j y‖ ^ 2 := by
  let a (z : UnitTorus) : EuclideanSpace ℂ J := (WithLp.equiv 2 (J → ℂ)).symm (fun j => φ j z)
  have hRoot (z : UnitTorus) : ‖a z‖ = screeningCutoffSquareRoot φ z := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ‖φ j z‖ ^ 2 = _
    rw [← hReal j z, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hNorm (z : UnitTorus) : 1 ≤ ‖a z‖ := by rw [hRoot]; exact screeningCutoffSquareRoot_pos φ hCover z
  have h₀ (z : UnitTorus) (j : J) : (‖a z‖⁻¹ • a z) j = normalizedScreeningCutoff φ hCover j z := by
    change (‖a z‖⁻¹ : ℝ) • φ j z = φ j z / (screeningCutoffSquareRoot φ z : ℂ)
    rw [hRoot, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  have hDelta := pow_le_pow_left₀ (norm_nonneg _) (norm_normalized_sub_le (a x) (a y) (hNorm x) (hNorm y)) 2
  rw [mul_pow, euclidean_norm_sq_eq, euclidean_norm_sq_eq] at hDelta
  have hEqL (j : J) : (‖a x‖⁻¹ • a x - ‖a y‖⁻¹ • a y) j =
      normalizedScreeningCutoff φ hCover j x - normalizedScreeningCutoff φ hCover j y := by
    change (‖a x‖⁻¹ • a x) j - (‖a y‖⁻¹ • a y) j = _
    rw [h₀, h₀]
  change (∑ j, ‖(‖a x‖⁻¹ • a x - ‖a y‖⁻¹ • a y) j‖ ^ 2) ≤ 2 ^ 2 * (∑ j, ‖φ j x - φ j y‖ ^ 2) at hDelta
  simp_rw [hEqL] at hDelta
  norm_num at hDelta ⊢
  exact hDelta

end FixedMass
