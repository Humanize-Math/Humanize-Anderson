import FixedMass.PhysicalExponentialTailIntegral

/-! A three-edge exponential estimate for differences of factored
nonlinear flow kernels. The same localization bound applies to each
source cell before conditional averaging. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem product_le_of_half_cost {a b d R : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : a ≤ b*Real.exp (-d)) (h₂ : a ≤ b*Real.exp (-R)) :
    a ≤ b*Real.exp (-(d/2+R/2)) := by
  apply (sq_le_sq₀ ha (mul_nonneg hb (Real.exp_nonneg _))).mp
  have h := mul_le_mul h₁ h₂ ha (mul_nonneg hb (Real.exp_nonneg _))
  rw [pow_two]
  exact h.trans_eq (by
    rw [mul_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-(d/2+R/2)) = -d+-R by push_cast; ring,Real.exp_add]
    ring)

set_option maxHeartbeats 1300000 in
theorem nonlinearLocalTripleProduct_abs_sub_le
    {X : Type*} [PseudoMetricSpace X]
    {r R γ C D : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (hγ : 0 < γ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A A' B B' H : X → X → ℝ) (z : X)
    (hA : ∀ x y, |A x y| ≤ C*Real.exp (-γ*(dist x y/r)))
    (hA' : ∀ x y, |A' x y| ≤ C*Real.exp (-γ*(dist x y/r)))
    (hB : ∀ x y, |B x y| ≤ C*Real.exp (-γ*(dist x y/r)))
    (hB' : ∀ x y, |B' x y| ≤ C*Real.exp (-γ*(dist x y/r)))
    (hH : ∀ x y, |H x y| ≤ D*Real.exp (-γ*(dist x y/r)))
    (hNearA : ∀ x y, dist x z ≤ R → dist y z ≤ R →
      |A x y-A' x y| ≤ C*Real.exp (-γ*(R/r)))
    (hNearB : ∀ x y, dist x z ≤ R → dist y z ≤ R →
      |B x y-B' x y| ≤ C*Real.exp (-γ*(R/r)))
    (x u v y : X) (hx : dist x z ≤ R/2) :
    |A x u*H u v*B v y-A' x u*H u v*B' v y| ≤
      (4*C^2*D)*Real.exp (-γ*(R/(4*r))) *
        (Real.exp (-(γ/2)*(dist x u/r))*Real.exp (-(γ/2)*(dist u v/r))*Real.exp (-(γ/2)*(dist v y/r))) := by
  classical
  let d₁ := dist x u/r
  let d₂ := dist u v/r
  let d₃ := dist v y/r
  have hd₁ : 0 ≤ d₁ := div_nonneg dist_nonneg hr.le
  have hd₂ : 0 ≤ d₂ := div_nonneg dist_nonneg hr.le
  have hd₃ : 0 ≤ d₃ := div_nonneg dist_nonneg hr.le
  have hC₂ : C ≤ 2*C := by linarith only [hC]
  by_cases hNear : dist u z ≤ R ∧ dist v z ≤ R ∧ dist y z ≤ R
  · have hx₀ : dist x z ≤ R := hx.trans (half_le_self hR)
    have hΔA₀ : |A x u-A' x u| ≤ (2*C)*Real.exp (-γ*d₁) :=
      (abs_sub _ _).trans ((add_le_add (hA x u) (hA' x u)).trans_eq (by dsimp only [d₁]; ring))
    have hΔA₁ : |A x u-A' x u| ≤ (2*C)*Real.exp (-γ*(R/r)) :=
      (hNearA x u hx₀ hNear.1).trans (mul_le_mul_of_nonneg_right hC₂ (Real.exp_nonneg _))
    have hΔB₀ : |B v y-B' v y| ≤ (2*C)*Real.exp (-γ*d₃) :=
      (abs_sub _ _).trans ((add_le_add (hB v y) (hB' v y)).trans_eq (by dsimp only [d₃]; ring))
    have hΔB₁ : |B v y-B' v y| ≤ (2*C)*Real.exp (-γ*(R/r)) :=
      (hNearB v y hNear.2.1 hNear.2.2).trans (mul_le_mul_of_nonneg_right hC₂ (Real.exp_nonneg _))
    have h2C : 0 ≤ 2*C := mul_nonneg (by norm_num) hC
    have hΔA := product_le_of_half_cost (d := γ*d₁) (R := γ*(R/r)) (abs_nonneg _) h2C
      (by simpa only [neg_mul] using hΔA₀) (by simpa only [neg_mul] using hΔA₁)
    have hΔB := product_le_of_half_cost (d := γ*d₃) (R := γ*(R/r)) (abs_nonneg _) h2C
      (by simpa only [neg_mul] using hΔB₀) (by simpa only [neg_mul] using hΔB₁)
    have hEq : A x u*H u v*B v y-A' x u*H u v*B' v y =
        (A x u-A' x u)*H u v*B v y+A' x u*H u v*(B v y-B' v y) := by ring
    rw [hEq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hE : Real.exp (-(γ*(R/r)/2)) ≤ Real.exp (-γ*(R/(4*r))) := by
      apply Real.exp_le_exp.mpr
      have hRr := div_nonneg hR hr.le
      rw [show R/(4*r) = (R/r)/4 by field_simp [hr.ne'] <;> ring_nf <;> simp]
      nlinarith only [mul_nonneg hγ.le hRr]
    have hHalf (d : ℝ) (hd : 0 ≤ d) : Real.exp (-γ*d) ≤ Real.exp (-(γ/2)*d) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hγ.le hd])
    have hE₁ : Real.exp (-(γ*d₁/2+γ*(R/r)/2)) ≤
        Real.exp (-(γ/2)*d₁)*Real.exp (-γ*(R/(4*r))) := by
      rw [show -(γ*d₁/2+γ*(R/r)/2) = -(γ/2)*d₁ + -(γ*(R/r)/2) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _)
    have hE₃ : Real.exp (-(γ*d₃/2+γ*(R/r)/2)) ≤
        Real.exp (-(γ/2)*d₃)*Real.exp (-γ*(R/(4*r))) := by
      rw [show -(γ*d₃/2+γ*(R/r)/2) = -(γ/2)*d₃ + -(γ*(R/r)/2) by ring,Real.exp_add]
      exact mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _)
    have hU (a b : X) :
        |H a b| ≤ D*Real.exp (-(γ/2)*(dist a b/r)) :=
      (hH a b).trans (mul_le_mul_of_nonneg_left (hHalf _ (div_nonneg dist_nonneg hr.le)) hD)
    have hVA : |A' x u| ≤ C*Real.exp (-(γ/2)*d₁) :=
      (hA' x u).trans (mul_le_mul_of_nonneg_left (hHalf d₁ hd₁) hC)
    have hVB : |B v y| ≤ C*Real.exp (-(γ/2)*d₃) :=
      (hB v y).trans (mul_le_mul_of_nonneg_left (hHalf d₃ hd₃) hC)
    have hDA := hΔA.trans (mul_le_mul_of_nonneg_left hE₁ (by positivity))
    have hDB := hΔB.trans (mul_le_mul_of_nonneg_left hE₃ (by positivity))
    exact (add_le_add
      (mul_le_mul (mul_le_mul hDA (hU u v) (abs_nonneg _) (by positivity)) hVB (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul hVA (hU u v) (abs_nonneg _) (by positivity)) hDB (abs_nonneg _) (by positivity))).trans_eq
        (by dsimp only [d₁,d₂,d₃]; ring)
  · have hChain : R/2 ≤ dist x u+dist u v+dist v y := by
      by_contra hn
      apply hNear
      have hxu : dist u z ≤ dist x u+dist x z := by simpa only [dist_comm u x] using dist_triangle u x z
      have huv : dist v z ≤ dist u v+dist u z := by simpa only [dist_comm v u] using dist_triangle v u z
      have hvy : dist y z ≤ dist v y+dist v z := by simpa only [dist_comm y v] using dist_triangle y v z
      exact ⟨by linarith only [hxu,hx,lt_of_not_ge hn,dist_nonneg (x := u) (y := v),dist_nonneg (x := v) (y := y)],
        by linarith only [huv,hxu,hx,lt_of_not_ge hn,dist_nonneg (x := v) (y := y)],
        by linarith only [hvy,huv,hxu,hx,lt_of_not_ge hn]⟩
    have hW : Real.exp (-γ*d₁)*Real.exp (-γ*d₂)*Real.exp (-γ*d₃) ≤
      Real.exp (-γ*(R/(4*r))) *
        (Real.exp (-(γ/2)*d₁)*Real.exp (-(γ/2)*d₂)*Real.exp (-(γ/2)*d₃)) := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hChain' : (R/2)/r ≤ d₁+d₂+d₃ := by
        dsimp only [d₁,d₂,d₃]
        rw [← add_div,← add_div]
        exact div_le_div_of_nonneg_right hChain hr.le
      rw [show R/(4*r) = ((R/2)/r)/2 by field_simp [hr.ne'] <;> ring_nf <;> simp]
      nlinarith only [mul_le_mul_of_nonneg_left hChain' hγ.le]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul]
    have hBound := add_le_add
      (mul_le_mul (mul_le_mul (hA x u) (hH u v) (abs_nonneg _) (by positivity)) (hB v y) (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul (hA' x u) (hH u v) (abs_nonneg _) (by positivity)) (hB' v y) (abs_nonneg _) (by positivity))
    refine hBound.trans ?_
    have hBound' : C*Real.exp (-γ*d₁)*(D*Real.exp (-γ*d₂))*(C*Real.exp (-γ*d₃)) +
        C*Real.exp (-γ*d₁)*(D*Real.exp (-γ*d₂))*(C*Real.exp (-γ*d₃)) =
        (2*C^2*D)*(Real.exp (-γ*d₁)*Real.exp (-γ*d₂)*Real.exp (-γ*d₃)) := by ring
    rw [hBound']
    have hCoeff : 2*C^2*D ≤ 4*C^2*D := by nlinarith only [mul_nonneg (sq_nonneg C) hD]
    have hW' : 0 ≤ Real.exp (-γ*(R/(4*r))) *
        (Real.exp (-(γ/2)*d₁)*Real.exp (-(γ/2)*d₂)*Real.exp (-(γ/2)*d₃)) := by positivity
    exact (mul_le_mul_of_nonneg_left hW (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hCoeff hW').trans_eq (by dsimp only [d₁,d₂,d₃]; ring))

end FixedMass
