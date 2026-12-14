import PAM4D.WilsonPhysicalRetainedSource
import PAM4D.HighCumulantSources

/-!
# The physical arity polynomial in the numerical bootstrap form
-/

open Finset
open scoped BigOperators Classical ENNReal

noncomputable section
namespace PAM4D

def wilsonInteriorAritySplits (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (k - 2)).image (fun a ↦ (a + 1, k - a))

theorem wilsonInteriorAritySplits_mem {k : ℕ} (hk : 2 ≤ k) {ab : ℕ × ℕ}
    (h : ab ∈ wilsonInteriorAritySplits k) : 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 + ab.2 = k + 1 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
  have ha := Finset.mem_Icc.mp ha
  simp only [Prod.mk.injEq, Prod.fst, Prod.snd]
  omega

def wilsonSourcePolynomial (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * (Y (k + 1) + ∑ a ∈ range k, ((k - 1).choose a : ℝ) * (Y (a + 1) * Y (k - a)))

theorem wilsonSourcePolynomial_continuous {S : Type*} [TopologicalSpace S] (Y : ℕ → S → ℝ)
    (hY : ∀ j, Continuous (Y j)) (k : ℕ) : Continuous (fun s ↦ wilsonSourcePolynomial (fun j ↦ Y j s) k) :=
  continuous_const.mul ((hY (k + 1)).add (continuous_finset_sum _ (fun a _ ↦
    continuous_const.mul ((hY (a + 1)).mul (hY (k - a))))))

theorem wilsonSourcePolynomial_one (Y : ℕ → ℝ) :
    wilsonSourcePolynomial Y 1 = Y 2 + Y 1 ^ 2 := by norm_num [wilsonSourcePolynomial, pow_two]

theorem wilsonSourcePolynomial_two (Y : ℕ → ℝ) :
    wilsonSourcePolynomial Y 2 = 2 * Y 3 + 4 * (Y 1 * Y 2) := by
  norm_num [wilsonSourcePolynomial, Finset.sum_range_succ]
  ring

theorem wilsonSourcePolynomial_high (Y : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    wilsonSourcePolynomial Y k =
      (k : ℝ) * Y (k + 1) + 2 * k * (Y 1 * Y k) +
        ∑ ab ∈ wilsonInteriorAritySplits k, (k : ℝ) * ((k - 1).choose (ab.1 - 1) : ℝ) * (Y ab.1 * Y ab.2) := by
  let F (a : ℕ) := ((k - 1).choose a : ℝ) * (Y (a + 1) * Y (k - a))
  have h₀ : 0 ∈ range k := mem_range.mpr (by omega)
  have h₁ : k - 1 ∈ (range k).erase 0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  have hRem : (((range k).erase 0).erase (k - 1)) = Finset.Icc 1 (k - 2) := by
    ext a
    simp only [mem_erase, mem_range, Finset.mem_Icc]
    omega
  have hF₀ : F 0 = Y 1 * Y k := by simp [F]
  have hF₁ : F (k - 1) = Y 1 * Y k := by
    simp [F, show k - 1 + 1 = k by omega, show k - (k - 1) = 1 by omega, mul_comm]
  have hI : (∑ ab ∈ wilsonInteriorAritySplits k, (k : ℝ) * ((k - 1).choose (ab.1 - 1) : ℝ) * (Y ab.1 * Y ab.2)) =
      (k : ℝ) * ∑ a ∈ Finset.Icc 1 (k - 2), F a := by
    unfold wilsonInteriorAritySplits
    rw [Finset.sum_image (fun a _ b _ h ↦ by have h' := congrArg Prod.fst h; omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [F, mul_assoc]
  unfold wilsonSourcePolynomial
  change (k : ℝ) * (Y (k + 1) + ∑ a ∈ range k, F a) = _
  rw [← sum_erase_add (range k) F h₀, ← sum_erase_add ((range k).erase 0) F h₁, hRem, hF₀, hF₁, hI]
  ring

theorem wilsonSourcePolynomial_nonneg (Y : ℕ → ℝ) (hY : ∀ j, 0 ≤ Y j) (k : ℕ) :
    0 ≤ wilsonSourcePolynomial Y k := by
  unfold wilsonSourcePolynomial
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hY _) (Finset.sum_nonneg fun a _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hY _) (hY _))))

theorem wilsonSourcePolynomial_ofReal (Y : ℕ → ℝ) (hY : ∀ j, 0 ≤ Y j) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    ENNReal.ofReal (C * wilsonSourcePolynomial Y k) = ENNReal.ofReal C * (k : ℝ≥0∞) *
      (ENNReal.ofReal (Y (k + 1)) + ∑ a ∈ range k, ((k - 1).choose a : ℝ≥0∞) *
        (ENNReal.ofReal (Y (a + 1)) * ENNReal.ofReal (Y (k - a)))) := by
  let F (a : ℕ) := ((k - 1).choose a : ℝ) * (Y (a + 1) * Y (k - a))
  have hF (a : ℕ) : 0 ≤ F a := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hY _) (hY _))
  unfold wilsonSourcePolynomial
  change ENNReal.ofReal (C * ((k : ℝ) * (Y (k + 1) + ∑ a ∈ range k, F a))) = _
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc,
    ENNReal.ofReal_add (hY _) (Finset.sum_nonneg fun a _ ↦ hF a), ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hF a)]
  congr 2
  apply congrArg (ENNReal.ofReal (Y (k + 1)) + ·)
  exact Finset.sum_congr rfl fun a _ ↦ by
    simp only [F, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul (hY _)]

end PAM4D
