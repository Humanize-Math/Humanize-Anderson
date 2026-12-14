import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Weighted geometric scale sums in the two consequences of the
v9 single-increment estimate. -/

open Filter Function
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_nonlinear_geometric_scale_log_sum_le {δ : ℝ} (hδ : 0 < δ) (p : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {η z : ℝ}, 0 < η → η ≤ 1 → 0 < z →
      ∀ s : Finset ℕ,
        (∑ j ∈ s, (η*Real.exp (-δ*(j : ℝ)))^2 *
          (1+|Real.log (η*Real.exp (-δ*(j : ℝ)))|+|Real.log z|)^p) ≤
          B*η^2*(1+|Real.log η|+|Real.log z|)^p := by
  let F (j : ℕ) := ((j : ℝ)+1)^p*Real.exp (-(2*δ)*(j : ℝ))
  have hF (j : ℕ) : 0 ≤ F j := by dsimp only [F]; positivity
  have hSumm : Summable F := by
    have h := (summable_nat_add_iff (f := fun j : ℕ ↦ (j:ℝ)^p*Real.exp (-(2*δ)*(j : ℝ))) 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul p (show 0 < 2*δ by positivity))
    refine (h.mul_left (Real.exp (2*δ))).congr ?_
    intro j
    simp only [Nat.cast_add,Nat.cast_one,F]
    rw [← mul_assoc,mul_comm (Real.exp (2*δ)),mul_assoc,← Real.exp_add]
    congr 2
    ring
  let K := max 1 δ
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let B := K^p*∑' j, F j
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg hK _) (tsum_nonneg hF)
  refine ⟨B,hB,?_⟩
  intro η z hη hη₁ hz s
  let U := 1+|Real.log η|+|Real.log z|
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hU₁ : 1 ≤ U := by dsimp only [U]; linarith only [abs_nonneg (Real.log η),abs_nonneg (Real.log z)]
  have hLogη : Real.log η ≤ 0 := Real.log_nonpos hη.le hη₁
  have hT (j : ℕ) : (η*Real.exp (-δ*(j : ℝ)))^2 *
      (1+|Real.log (η*Real.exp (-δ*(j : ℝ)))|+|Real.log z|)^p ≤
      (η^2*U^p*K^p)*F j := by
    have hlog : Real.log (η*Real.exp (-δ*(j : ℝ))) = Real.log η-δ*(j : ℝ) := by
      rw [Real.log_mul hη.ne' (Real.exp_pos _).ne',Real.log_exp]
      ring
    have hlog₀ : Real.log η-δ*(j : ℝ) ≤ 0 :=
      sub_nonpos.mpr (hLogη.trans (by positivity))
    have hAbs : |Real.log (η*Real.exp (-δ*(j : ℝ)))| = |Real.log η|+δ*(j : ℝ) := by
      rw [hlog,abs_of_nonpos hlog₀,abs_of_nonpos hLogη]
      ring
    have hW : U+δ*(j : ℝ) ≤ U*K*((j : ℝ)+1) := by
      have hKδ : δ ≤ K := le_max_right _ _
      have hK₁ : 1 ≤ K := le_max_left _ _
      have h1 := mul_le_mul_of_nonneg_left hK₁ hU
      have h2 := mul_le_mul_of_nonneg_right (hKδ.trans (le_mul_of_one_le_left hK hU₁)) (Nat.cast_nonneg j)
      nlinarith only [h1,h2]
    have hPow : (1+|Real.log (η*Real.exp (-δ*(j : ℝ)))|+|Real.log z|)^p ≤ (U*K*((j : ℝ)+1))^p := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [hAbs,show 1+(|Real.log η|+δ*(j : ℝ))+|Real.log z| = U+δ*(j : ℝ) by dsimp only [U]; ring]
      exact hW
    refine (mul_le_mul_of_nonneg_left hPow (sq_nonneg _)).trans_eq ?_
    dsimp only [F]
    rw [mul_pow,mul_pow,mul_pow,← Real.exp_nat_mul]
    push_cast
    rw [show (2:ℝ)*(-δ*(j : ℝ)) = -(2*δ)*(j : ℝ) by ring]
    ring
  calc
    _ ≤ ∑ j ∈ s, (η^2*U^p*K^p)*F j := Finset.sum_le_sum fun j _ ↦ hT j
    _ = (η^2*U^p*K^p)*(∑ j ∈ s, F j) := by rw [Finset.mul_sum]
    _ ≤ (η^2*U^p*K^p)*(∑' j, F j) :=
      mul_le_mul_of_nonneg_left (hSumm.sum_le_tsum s (fun j _ ↦ hF j)) (by positivity)
    _ = _ := by dsimp only [B,U]; ring

end FixedMass
