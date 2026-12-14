import FixedMass.CoreStripPhysicalRates

/-! The inverse-power screening jumps and the ordinary hierarchy
errors are small after covariance normalization on the L clock. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

def covarianceClockErrorRate (strength : ℝ) (p : ℕ) (L r : ℝ) : ℝ :=
  let g := strength*L^(-1/2 : ℝ)
  (1+Real.log L)^p*(L*g^5+g^4+g^3)+L*g^4*r^2+L^(-3 : ℝ)

set_option maxHeartbeats 1300000 in
theorem tendsto_covarianceClockErrorRate_normalized {I : Type*} {l : Filter I}
    (strength : ℝ) (p : ℕ) (L r : I → ℝ) (hL : Tendsto L l atTop) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ L i*covarianceClockErrorRate strength p (L i) (r i)) l (𝓝 0) := by
  let w (a : ℝ) (i : I) := (1+Real.log (L i))^p*(L i)^(-a)
  have hW (a : ℝ) (ha : 1/4 ≤ a) : Tendsto (w a) l (𝓝 0) :=
    (tendsto_coarse_logPower_mul_rpow p ha).comp hL
  have h1 := (hW (1/2) (by norm_num)).const_mul (strength^5+strength^3)
  have h2 := (hW 1 (by norm_num)).const_mul (strength^4)
  have h3 := (hr.pow 2).const_mul (strength^4)
  have h4 := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2 by norm_num)).comp hL
  have h := h1.add (h2.add (h3.add h4))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop (0 : ℝ)] with i hi
  let x := L i
  let g := strength*x^(-1/2 : ℝ)
  have hg (k : ℕ) : g^k = strength^k*x^((-1/2 : ℝ)*k) := by
    dsimp only [g]
    rw [mul_pow,← Real.rpow_mul_natCast hi.le]
  have ha : x*(x*(g^5)) = strength^5*x^(-(1/2):ℝ) := by
    rw [hg]
    have h : x*x*x^((-1/2:ℝ)*(5:ℕ)) = x^(-(1/2):ℝ) := by
      nth_rw 1 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hi,← Real.rpow_add hi]
      congr 1
      norm_num
    rw [← h]
    ring
  have hb : x*g^4 = strength^4*x^(-1:ℝ) := by
    rw [hg]
    have h : x*x^((-1/2:ℝ)*(4:ℕ)) = x^(-1:ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hi]
      congr 1
      norm_num
    rw [← h]
    ring
  have hc : x*g^3 = strength^3*x^(-(1/2):ℝ) := by
    rw [hg]
    have h : x*x^((-1/2:ℝ)*(3:ℕ)) = x^(-(1/2):ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hi]
      congr 1
      norm_num
    rw [← h]
    ring
  have hd : x*(x*g^4) = strength^4 := by
    rw [hb,Real.rpow_neg_one]
    field_simp
  have he : x*x^(-3:ℝ) = x^(-2:ℝ) := by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hi]
    congr 1
    norm_num
  change (strength^5+strength^3)*w (1/2) i+(strength^4*w 1 i+(strength^4*(r i)^2+x^(-2:ℝ))) =
    x*covarianceClockErrorRate strength p x (r i)
  change _ = x*((1+Real.log x)^p*(x*g^5+g^4+g^3)+x*g^4*(r i)^2+x^(-3:ℝ))
  simp only [w,← show x = L i from rfl, mul_add,← mul_assoc]
  linear_combination -(1+Real.log x)^p*(ha+hb+hc)-(r i)^2*hd-he

theorem tendsto_covarianceClock_error_of_budget {I : Type*} {l : Filter I}
    {L S M D : I → ℝ} {e : I → ℂ} {κ B : ℝ} (hκ : 0 ≤ κ)
    (hD : Tendsto (fun i ↦ L i*D i) l (𝓝 0))
    (h : ∀ᶠ i in l, 0 ≤ L i ∧ 0 ≤ M i ∧ 0 ≤ D i ∧ S i ≤ L i ∧ L i*M i ≤ B ∧
      ‖e i‖ ≤ D i*Real.exp ((2*κ*M i)*S i)) :
    Tendsto (fun i ↦ L i*‖e i‖) l (𝓝 0) := by
  have hLim := hD.mul_const (Real.exp (2*κ*B))
  rw [zero_mul] at hLim
  refine squeeze_zero' ?_ ?_ hLim
  · filter_upwards [h] with i hi
    exact mul_nonneg hi.1 (norm_nonneg _)
  · filter_upwards [h] with i hi
    obtain ⟨hL,hM,hD,hS,hB,hE⟩ := hi
    have hE' : Real.exp ((2*κ*M i)*S i) ≤ Real.exp (2*κ*B) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*κ*M i)
      have h' := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2*κ)
      linarith only [h,h']
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hE' hD)) hL

end FixedMass
