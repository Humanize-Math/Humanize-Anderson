import FixedMass.RareMarkedWeightedCellLp
import Mathlib.Analysis.SpecificLimits.Normed

/-! A polynomial number of localization colours does not change the
exponential size of the dyadic remainder in v9, §4.4. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace FixedMass

theorem exists_sum_dyadic_polynomial_exp_le {γ : ℝ} (hγ : 0 < γ) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n₀ : ℝ}, 1 ≤ n₀ → ∀ N : ℕ,
      (∑ ℓ ∈ Finset.range N, (1+2^(ℓ+1)*n₀)^p*Real.exp (-(γ*(2^ℓ*n₀)))) ≤
        C*Real.exp (-(γ*n₀/2)) := by
  let q := Real.exp (-γ/2)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.2 (by linarith only [hγ])
  let D := (3* (2/γ))^p*(p.factorial:ℝ)
  let C := D/(1-q)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 ≤ C := div_nonneg hD (sub_nonneg.mpr hq₁.le)
  refine ⟨C,hC,?_⟩
  intro n₀ hn₀ N
  let n (ℓ : ℕ) := (2:ℝ)^ℓ*n₀
  have hn (ℓ : ℕ) : n₀+(ℓ:ℝ) ≤ n ℓ := by
    induction ℓ with
    | zero => simp [n]
    | succ ℓ ih =>
      rw [show n (ℓ+1) = 2*n ℓ by dsimp only [n]; rw [pow_succ]; ring]
      push_cast
      have := Nat.cast_nonneg (α := ℝ) ℓ
      linarith only [ih,hn₀,this]
  have hPoint (ℓ : ℕ) :
      (1+n (ℓ+1))^p*Real.exp (-(γ*n ℓ)) ≤
        (D*Real.exp (-(γ*n₀/2)))*q^ℓ := by
    have hn' : 1 ≤ n ℓ := by linarith only [hn ℓ,hn₀,Nat.cast_nonneg (α := ℝ) ℓ]
    have hn₀' : 0 ≤ n ℓ := zero_le_one.trans hn'
    have hsucc : n (ℓ+1) = 2*n ℓ := by dsimp only [n]; rw [pow_succ]; ring
    let a := γ*n ℓ/2
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hFact : 0 < (p.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos p
    have hPow := (div_le_iff₀ hFact).1 (Real.pow_div_factorial_le_exp a ha p)
    have hScale : (3*n ℓ)^p = (3*(2/γ))^p*a^p := by
      rw [← mul_pow]
      congr 1
      dsimp only [a]
      field_simp [hγ.ne'] <;> ring
    have hE : Real.exp (-(γ*n ℓ)) = (Real.exp (-a))^2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      dsimp only [a]
      ring
    have hA : (3*n ℓ)^p * Real.exp (-(γ*n ℓ)) ≤ D*Real.exp (-a) := by
      rw [hScale,hE]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPow (show 0 ≤ (3*(2/γ))^p by positivity)) (sq_nonneg (Real.exp (-a)))
      refine h.trans_eq ?_
      dsimp only [D]
      calc
        _ = ((3*(2/γ))^p*(p.factorial:ℝ))*(Real.exp a*Real.exp (-a))*Real.exp (-a) := by ring
        _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    rw [hsucc]
    calc
      _ ≤ (3*n ℓ)^p * Real.exp (-(γ*n ℓ)) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hn']) _) (Real.exp_nonneg _)
      _ ≤ D*Real.exp (-a) := hA
      _ ≤ D*Real.exp (-(γ*n₀/2)+(-γ/2)*(ℓ:ℝ)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hD
        have h := mul_le_mul_of_nonneg_left (hn ℓ) hγ.le
        dsimp only [a]
        linarith only [h]
      _ = _ := by
        dsimp only [q]
        rw [Real.exp_add,← Real.exp_nat_mul,mul_comm (-γ/2)]
        ring
  have hT := (summable_geometric_of_lt_one hq₀ hq₁).sum_le_tsum (Finset.range N)
    (fun ℓ _ => pow_nonneg hq₀ ℓ)
  rw [tsum_geometric_of_lt_one hq₀ hq₁] at hT
  calc
    _ ≤ ∑ ℓ ∈ Finset.range N, (D*Real.exp (-(γ*n₀/2)))*q^ℓ :=
      Finset.sum_le_sum fun ℓ _ => hPoint ℓ
    _ ≤ (D*Real.exp (-(γ*n₀/2)))*(1-q)⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by dsimp only [C]; ring

end FixedMass
