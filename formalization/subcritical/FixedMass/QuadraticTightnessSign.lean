import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A randomized bilinear test for the Hilbert–Schmidt norm

Two independent finite sign vectors give a second moment equal to the
squared Hilbert–Schmidt norm and a dimension-independent fourth moment
bound. The proof uses finite averages and polarization is used in the
application to random symmetric quadratic forms.
-/

open Finset
open scoped BigOperators

namespace FixedMass

noncomputable section

def randomSign (b : Bool) : ℝ := if b then 1 else -1

def signLinear {n : ℕ} (a : Fin n → ℝ) (s : Fin n → Bool) : ℝ :=
  ∑ i, a i * randomSign (s i)

private theorem expect_sign_cons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 s, F s) = 𝔼 t : Fin n → Bool, 𝔼 b : Bool, F (Fin.cons b t) := by
  have h := Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
    (fun p ↦ F (Fin.cons p.1 p.2)) F (fun _ ↦ rfl)
  rw [← h]
  have hProd := Finset.expect_product (s := (univ : Finset Bool))
    (t := (univ : Finset (Fin n → Bool))) (fun p ↦ F (Fin.cons p.1 p.2))
  rw [Finset.univ_product_univ] at hProd
  rw [hProd]
  exact Finset.expect_comm _ _ _

private theorem signLinear_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b : Bool)
    (t : Fin n → Bool) :
    signLinear a (Fin.cons b t) = a 0 * randomSign b + signLinear (fun i ↦ a i.succ) t := by
  rw [signLinear, Fin.sum_univ_succ]
  simp [signLinear]

private theorem expect_sign_shift_sq (a x : ℝ) :
    (𝔼 b : Bool, (a * randomSign b + x) ^ 2) = a ^ 2 + x ^ 2 := by
  rw [Finset.expect_univ, Fintype.sum_bool]
  norm_num [randomSign, NNRat.smul_def]
  ring

private theorem expect_sign_shift_fourth (a x : ℝ) :
    (𝔼 b : Bool, (a * randomSign b + x) ^ 4) = a ^ 4 + 6 * a ^ 2 * x ^ 2 + x ^ 4 := by
  rw [Finset.expect_univ, Fintype.sum_bool]
  norm_num [randomSign, NNRat.smul_def]
  ring

theorem signLinear_second {n : ℕ} (a : Fin n → ℝ) :
    (𝔼 s, signLinear a s ^ 2) = ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp [signLinear]
  | succ n ih =>
    rw [expect_sign_cons]
    simp_rw [signLinear_cons, expect_sign_shift_sq, Finset.expect_add_distrib,
      Fintype.expect_const, ih, Fin.sum_univ_succ]

theorem signLinear_fourth_le {n : ℕ} (a : Fin n → ℝ) :
    (𝔼 s, signLinear a s ^ 4) ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  induction n with
  | zero => simp [signLinear]
  | succ n ih =>
    rw [expect_sign_cons]
    simp_rw [signLinear_cons, expect_sign_shift_fourth, Finset.expect_add_distrib,
      Fintype.expect_const, ← Finset.mul_expect, signLinear_second]
    rw [Fin.sum_univ_succ]
    have h := ih (fun i ↦ a i.succ)
    nlinarith [show 0 ≤ a 0 ^ 4 by positivity]

def signBilinear {m n : ℕ} (B : Fin m → Fin n → ℝ) (s : Fin m → Bool)
    (t : Fin n → Bool) : ℝ :=
  signLinear (fun i ↦ signLinear (B i) t) s

def matrixSquaredNorm {m n : ℕ} (B : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, B i j ^ 2

theorem signBilinear_second {m n : ℕ} (B : Fin m → Fin n → ℝ) :
    (𝔼 t, 𝔼 s, signBilinear B s t ^ 2) = matrixSquaredNorm B := by
  simp_rw [signBilinear, signLinear_second, Finset.expect_sum_comm, signLinear_second,
    matrixSquaredNorm]

private theorem expect_sq_product_signLinear {n : ℕ} (a b : Fin n → ℝ) :
    (𝔼 t, signLinear a t ^ 2 * signLinear b t ^ 2) ≤
      3 * (∑ j, a j ^ 2) * (∑ j, b j ^ 2) := by
  let A := ∑ j, a j ^ 2
  let D := ∑ j, b j ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h := Finset.expect_mul_sq_le_sq_mul_sq univ
    (fun t ↦ signLinear a t ^ 2) (fun t ↦ signLinear b t ^ 2)
  simp only [← pow_mul] at h
  have h4a := signLinear_fourth_le a
  have h4b := signLinear_fourth_le b
  have haux : (𝔼 t, signLinear a t ^ 4) * (𝔼 t, signLinear b t ^ 4) ≤
      (3 * A ^ 2) * (3 * D ^ 2) :=
    mul_le_mul h4a h4b (Finset.expect_nonneg fun _ _ ↦ by positivity) (by positivity)
  have heq : (3 * A ^ 2) * (3 * D ^ 2) = (3 * A * D) ^ 2 := by ring
  rw [heq] at haux
  exact (sq_le_sq₀ (Finset.expect_nonneg fun _ _ ↦ by positivity)
    (by positivity : 0 ≤ 3 * A * D)).mp (h.trans haux)

theorem signBilinear_fourth_le {m n : ℕ} (B : Fin m → Fin n → ℝ) :
    (𝔼 t, 𝔼 s, signBilinear B s t ^ 4) ≤ 9 * matrixSquaredNorm B ^ 2 := by
  have hFirst : (𝔼 t, 𝔼 s, signBilinear B s t ^ 4) ≤
      𝔼 t, 3 * (∑ i, signLinear (B i) t ^ 2) ^ 2 :=
    Finset.expect_le_expect fun t _ ↦ signLinear_fourth_le (fun i ↦ signLinear (B i) t)
  refine hFirst.trans ?_
  simp only [← Finset.mul_expect, pow_two, Finset.sum_mul_sum, Finset.expect_sum_comm]
  calc
    _ ≤ 3 * ∑ i, ∑ j, 3 * (∑ k, B i k ^ 2) * (∑ k, B j k ^ 2) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          simpa only [pow_two] using expect_sq_product_signLinear (B i) (B j)) (by norm_num)
    _ = _ := by
      unfold matrixSquaredNorm
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

/-- A finite Paley–Zygmund estimate with a mean-square threshold. -/
theorem finite_expect_tail_ge {𝔽 : Type*} [Fintype 𝔽] [Nonempty 𝔽]
    (X : 𝔽 → ℝ) {a K S : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hS : 0 < S)
    (h2 : (𝔼 s, X s ^ 2) = S) (h4 : (𝔼 s, X s ^ 4) ≤ K * S ^ 2)
    (haS : 2 * a ^ 2 ≤ S) :
    1 / (4 * K) ≤ 𝔼 s, if a < |X s| then (1 : ℝ) else 0 := by
  let W (s : 𝔽) : ℝ := if a < |X s| then 1 else 0
  have hW (s : 𝔽) : W s ≥ 0 := by
    dsimp [W]
    split_ifs <;> norm_num
  have hOut : (𝔼 s, if a < |X s| then (0 : ℝ) else X s ^ 2) ≤ a ^ 2 := by
    apply Finset.expect_le univ_nonempty
    intro s _
    split_ifs with hs
    · positivity
    · rw [← sq_abs (X s)]
      exact (sq_le_sq₀ (abs_nonneg _) ha).2 (le_of_not_gt hs)
  have hSplit : S = (𝔼 s, X s ^ 2 * W s) +
      (𝔼 s, if a < |X s| then (0 : ℝ) else X s ^ 2) := by
    rw [← h2, ← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro s _
    dsimp [W]
    split_ifs <;> simp
  have hHalf : S / 2 ≤ 𝔼 s, X s ^ 2 * W s := by linarith
  have hCauchy := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset 𝔽)
    (fun s ↦ X s ^ 2) W
  have hWSq (s : 𝔽) : W s ^ 2 = W s := by
    dsimp [W]
    split_ifs <;> norm_num
  simp only [← pow_mul, hWSq] at hCauchy
  have hprob : 0 ≤ 𝔼 s, W s := Finset.expect_nonneg (fun s _ ↦ hW s)
  have hh : (S / 2) ^ 2 ≤ K * S ^ 2 * (𝔼 s, W s) :=
    ((sq_le_sq₀ (by positivity) (le_trans (by positivity) hHalf)).2 hHalf).trans
      (hCauchy.trans (mul_le_mul_of_nonneg_right h4 hprob))
  change 1 / (4 * K) ≤ 𝔼 s, W s
  apply (div_le_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_right _ (by positivity : 0 < S ^ 2)
  calc
    1 * S ^ 2 = 4 * (S / 2) ^ 2 := by ring
    _ ≤ 4 * (K * S ^ 2 * (𝔼 s, W s)) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

/-- At least one in 36 sign pairs see a fixed part of the size of the
matrix. The estimate holds for every rectangular real matrix. -/
theorem signBilinear_tail_ge {m n : ℕ} (B : Fin m → Fin n → ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hpos : 0 < matrixSquaredNorm B)
    (hLarge : 2 * a ^ 2 ≤ matrixSquaredNorm B) :
    1 / 36 ≤ 𝔼 p : (Fin n → Bool) × (Fin m → Bool),
      if a < |signBilinear B p.2 p.1| then (1 : ℝ) else 0 := by
  let X (p : (Fin n → Bool) × (Fin m → Bool)) := signBilinear B p.2 p.1
  have hProduct (F : ((Fin n → Bool) × (Fin m → Bool)) → ℝ) :
      (𝔼 p, F p) = 𝔼 t, 𝔼 s, F (t, s) := by
    simpa only [Finset.univ_product_univ] using
      Finset.expect_product (s := (univ : Finset (Fin n → Bool)))
        (t := (univ : Finset (Fin m → Bool))) F
  have h2 : (𝔼 p, X p ^ 2) = matrixSquaredNorm B := by rw [hProduct]; exact signBilinear_second B
  have h4 : (𝔼 p, X p ^ 4) ≤ 9 * matrixSquaredNorm B ^ 2 := by
    rw [hProduct]
    exact signBilinear_fourth_le B
  norm_num at ⊢
  have h := finite_expect_tail_ge X ha (by norm_num : (0 : ℝ) < 9) hpos h2 h4 hLarge
  norm_num at h
  exact h

end
end FixedMass
