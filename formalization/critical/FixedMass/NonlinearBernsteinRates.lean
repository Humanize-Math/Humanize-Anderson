import FixedMass.NonlinearBernsteinLocalApprox

/-! The two powers of the moderate-deviation parameter in the v9
single-increment estimate. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1300000 in
theorem measure_nonlinearLocalApprox_single_increment_le
    {K : Type*} [Fintype K] {J : K → Type*} [∀ k, Fintype (J k)]
    (Z : Ω → ℝ) (X : ∀ k, J k → Ω → ℝ)
    (hX : ∀ k i, Measurable (X k i)) (hInd : ∀ k, iIndepFun (X k) μ)
    {S D v W q L z J₀ E : ℝ} (p₀ : ℕ)
    (hS : 0 ≤ S) (hD : 0 < D) (hDS : D ≤ S)
    (hv : 0 ≤ v) (hW : 0 < W) (hq : 0 < q) (hL : 1 ≤ L) (hz : 0 < z) (hJ₀ : 0 < J₀)
    (hCount : (Fintype.card K : ℝ) ≤ Real.exp (L*z^2))
    (hPow : ∀ k i (n : ℕ), Integrable (fun p ↦ |X k i p|^n) μ)
    (hMom : ∀ k i (n : ℕ),
      (∫ p, |X k i p|^n ∂μ) ≤ (S*(1+Real.log L)^p₀/L+(D/L)*n)^n)
    (w : ∀ k, J k → ℝ) (hw₁ : ∀ k i, |w k i| ≤ W)
    (hw₂ : ∀ k, q^4*(∑ i, w k i^2) ≤ v)
    (hApprox : ∀ᵐ p ∂μ, |Z p-(∑ k, ∑ i, q^2*w k i*(X k i p-∫ u, X k i u ∂μ))| ≤ E) :
    let c := 16*Real.exp 5
    let A₁ := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*c)*S*Real.sqrt (v*(J₀+1))
    let A₂ := 8*c*D*W*(J₀+1)
    μ.real {p | (Fintype.card K : ℝ)*(A₁*(z/Real.sqrt L)*(1+Real.log L)^p₀+A₂*z^2*q^2)+E < |Z p|} ≤
      4*Real.exp (-(J₀*L*z^2)) := by
  intro c A₁ A₂
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog := Real.log_nonneg hL
  let τ := (J₀+1)*L*z^2
  let s := S*(1+Real.log L)^p₀/L
  let d := D/L
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hd : 0 < d := div_pos hD hL₀
  have hds : d ≤ s := div_le_div_of_nonneg_right
    (hDS.trans (le_mul_of_one_le_right hS (one_le_pow₀ (le_add_of_nonneg_right hLog)))) hL₀.le
  have h := measure_nonlinearLocalApprox_abs_gt_le Z X hX hInd hs hd hds hv hW hq hτ hPow hMom w hw₁ hw₂ hApprox
  have hSq : Real.sqrt (v*τ) = Real.sqrt (v*(J₀+1))*Real.sqrt L*z := by
    rw [show v*τ = (v*(J₀+1))*L*z^2 by dsimp only [τ]; ring,
      Real.sqrt_mul (show 0 ≤ (v*(J₀+1))*L by positivity),
      Real.sqrt_mul (show 0 ≤ v*(J₀+1) by positivity),Real.sqrt_sq hz.le]
  have hA : (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*c)*s*Real.sqrt (v*τ)+8*c*d*(W*q^2)*τ =
      A₁*(z/Real.sqrt L)*(1+Real.log L)^p₀+A₂*z^2*q^2 := by
    rw [hSq]
    dsimp only [s,d,τ,A₁,A₂]
    have hRatio : Real.sqrt L/L = (Real.sqrt L)⁻¹ := by
      field_simp [hL₀.ne',(Real.sqrt_pos.mpr hL₀).ne']
    rw [div_eq_mul_inv z _,← hRatio]
    field_simp [hL₀.ne']
    ring
  have hTail : μ.real {p | (Fintype.card K : ℝ)*(A₁*(z/Real.sqrt L)*(1+Real.log L)^p₀+
      A₂*z^2*q^2)+E < |Z p|} ≤ (4*(Fintype.card K : ℝ))*Real.exp (-τ) := by
    rw [← hA]
    exact h
  refine hTail.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (by norm_num)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp only [τ]
  ring

end FixedMass
