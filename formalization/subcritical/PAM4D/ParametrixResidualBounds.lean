import PAM4D.ParametrixResidual
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric sums of the counterterm products in the numerical residual

At a fixed parametrix degree, the over-cutoff total degrees are distinct.
Their geometric sum costs one factor (1-b)⁻¹, and summing the positive
parametrix degrees costs a single factor N.
-/

open Finset Set
open scoped BigOperators

noncomputable section

namespace PAM4D

theorem finite_geometric_tail_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) (hb₁ : b < 1) (hi : InjOn d S) (hd : ∀ i ∈ S, n ≤ d i) :
    (∑ i ∈ S, b ^ (d i)) ≤ b ^ n / (1 - b) := by
  classical
  let e (i : ι) := d i - n
  have he : InjOn e S := by
    intro i hiS j hjS hij
    apply hi hiS hjS
    change d i - n = d j - n at hij
    have h₁ := hd i hiS
    have h₂ := hd j hjS
    omega
  have hEq : (∑ i ∈ S, b ^ (d i)) = b ^ n * ∑ k ∈ S.image e, b ^ k := by
    rw [sum_image he, mul_sum]
    apply sum_congr rfl
    intro i hiS
    rw [← pow_add]
    congr 1
    dsimp [e]
    have h := hd i hiS
    omega
  rw [hEq, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
  rw [← tsum_geometric_of_lt_one hb hb₁]
  exact (summable_geometric_of_lt_one hb hb₁).sum_le_tsum _ (fun k _ ↦ pow_nonneg hb k)

/-- Pure bare terms above the cutoff and the remaining products with a
positive-degree coefficient have different geometric powers. -/
theorem parametrixResidual_bare_tail (N : ℕ) (Q : Finset ℕ) (hN : 2 ≤ N) {b : ℝ}
    (hb : 0 ≤ b) (hb₁ : b < 1) :
    (∑ q ∈ Q.filter (fun q ↦ N < 2 * q), b ^ (2 * q - 2)) ≤ b ^ (N - 1) / (1 - b) ∧
    (∑ j ∈ (range (N + 1)).erase 0, ∑ q ∈ Q.filter (fun q ↦ N < 2 * q + j),
      b ^ (2 * q + j - 3)) ≤ (N : ℝ) * (b ^ (N - 2) / (1 - b)) := by
  constructor
  · refine finite_geometric_tail_le _ (fun q ↦ 2 * q - 2) (N - 1) hb hb₁ ?_ ?_
    · intro q hq r hr he
      have hq' := (mem_filter.mp hq).2
      have hr' := (mem_filter.mp hr).2
      change 2 * q - 2 = 2 * r - 2 at he
      omega
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      change N - 1 ≤ 2 * q - 2
      omega
  · calc
      _ ≤ ∑ _j ∈ (range (N + 1)).erase 0, b ^ (N - 2) / (1 - b) := by
        apply sum_le_sum
        intro j _
        refine finite_geometric_tail_le _ (fun q ↦ 2 * q + j - 3) (N - 2) hb hb₁ ?_ ?_
        · intro q hq r hr he
          have hq' := (mem_filter.mp hq).2
          have hr' := (mem_filter.mp hr).2
          change 2 * q + j - 3 = 2 * r + j - 3 at he
          omega
        · intro q hq
          have hq' := (mem_filter.mp hq).2
          change N - 2 ≤ 2 * q + j - 3
          omega
      _ = _ := by simp

/-- The three estimates of the numerical defect (noise, bare zero mode,
and bare products with positive-degree coefficients) all fit into the
single envelope used on the inversion line. -/
theorem parametrixResidual_three_rates {N : ℕ} (hN : 2 ≤ N) {ε L g h b A R : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 1 ≤ L) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 2) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hgscale : h ≤ R * (g * b)) (hnscale : (N : ℝ) * h ≤ R * b ^ 2)
    {noise bareZero barePositive : ℝ}
    (hNoise : noise ≤ A * L ^ 3 * ε⁻¹ ^ 5 * h * b ^ (N - 1))
    (hBareZero : bareZero ≤ A * ε⁻¹ ^ 2 * h * (b ^ (N - 1) / (1 - b)))
    (hBarePositive : barePositive ≤ A * L ^ 2 * ε⁻¹ ^ 4 * h * g * ((N : ℝ) * (b ^ (N - 2) / (1 - b)))) :
    noise + bareZero + barePositive ≤ (5 * A * R) * (L ^ 3 * ε⁻¹ ^ 5 * g * b ^ N) := by
  have hεinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hL₀ : 0 ≤ L := by linarith
  have hden : 0 < 1 - b := by linarith
  have hInv : (1 - b)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hden]
    linarith
  have hLpow : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by omega)
  have hεpow₂ : ε⁻¹ ^ 2 ≤ ε⁻¹ ^ 5 := pow_le_pow_right₀ hεinv (by omega)
  have hεpow₄ : ε⁻¹ ^ 4 ≤ ε⁻¹ ^ 5 := pow_le_pow_right₀ hεinv (by omega)
  have hbpow₁ : b * b ^ (N - 1) = b ^ N := by rw [← pow_succ']; congr 1; omega
  have hbpow₂ : b ^ 2 * b ^ (N - 2) = b ^ N := by rw [← pow_add]; congr 1; omega
  let M := L ^ 3 * ε⁻¹ ^ 5 * g * b ^ N
  have hN' : noise ≤ (A * R) * M := by
    refine hNoise.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgscale (by positivity : 0 ≤ A * L ^ 3 * ε⁻¹ ^ 5)) (by positivity)).trans_eq ?_)
    dsimp only [M]
    calc
      _ = (A * R) * (L ^ 3 * ε⁻¹ ^ 5 * g * (b * b ^ (N - 1))) := by ring
      _ = _ := by rw [hbpow₁]
  have hZ' : bareZero ≤ (2 * A * R) * M := by
    have hLε : ε⁻¹ ^ 2 ≤ L ^ 3 * ε⁻¹ ^ 5 := hεpow₂.trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL))
    have hh' : h * (b ^ (N - 1) / (1 - b)) ≤ 2 * R * g * b ^ N := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul hgscale (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity) (by positivity)).trans_eq ?_
      calc
        _ = 2 * R * g * (b * b ^ (N - 1)) := by ring
        _ = _ := by rw [hbpow₁]
    refine hBareZero.trans ?_
    calc
      _ = (A * ε⁻¹ ^ 2) * (h * (b ^ (N - 1) / (1 - b))) := by ring
      _ ≤ (A * (L ^ 3 * ε⁻¹ ^ 5)) * (2 * R * g * b ^ N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLε hA) hh' (by positivity) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hP' : barePositive ≤ (2 * A * R) * M := by
    have hLε := mul_le_mul hLpow hεpow₄ (by positivity) (by positivity)
    have hh' : ((N : ℝ) * h) * (b ^ (N - 2) / (1 - b)) ≤ 2 * R * b ^ N := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul hnscale (mul_le_mul_of_nonneg_left hInv (by positivity)) (by positivity) (by positivity)).trans_eq ?_
      calc
        _ = 2 * R * (b ^ 2 * b ^ (N - 2)) := by ring
        _ = _ := by rw [hbpow₂]
    refine hBarePositive.trans ?_
    calc
      _ = (A * (L ^ 2 * ε⁻¹ ^ 4) * g) * (((N : ℝ) * h) * (b ^ (N - 2) / (1 - b))) := by ring
      _ ≤ (A * (L ^ 3 * ε⁻¹ ^ 5) * g) * (2 * R * b ^ N) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLε hA) hg)
          hh' (by positivity) (by positivity)
      _ = _ := by dsimp [M]; ring
  exact (add_le_add (add_le_add hN' hZ') hP').trans_eq (by ring)

end PAM4D
