import FixedMass.PhysicalCoupledPoissonDecay

/-! Uniformly in the current radius, the four non-reference terms
of the physical Poisson envelope remain exponentially small after rate
integration. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

set_option maxHeartbeats 2300000 in
theorem eventually_physicalPoisson_nonreference_terms_le
    {Q H M J U P C E S β A : ℝ}
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hM : 0 ≤ M) (hJ : 0 ≤ J) (hU : 0 ≤ U)
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hE : 0 ≤ E) (hS : 0 ≤ S) (hβ : 0 < β) (hA : 12 ≤ A) :
    ∀ᶠ L : ℝ in atTop,
    ∀ {rate score moment transfer ref clip tail dropped total : ℝ},
      0 ≤ rate → 0 ≤ score → 0 ≤ moment → 0 ≤ transfer → 0 ≤ ref → 0 ≤ clip →
      0 ≤ tail → 0 ≤ dropped → 0 ≤ total →
      rate ≤ Q*L^2*Real.exp (4*L) → score ≤ H*L^9 → moment ≤ M*L^10*Real.exp (8*L) →
      transfer ≤ J*L*Real.exp (2*L) → ref ≤ U*L^2 →
      clip ≤ P*Real.exp (-A*L) → tail ≤ C*Real.exp (-(β*L^2)) →
      dropped ≤ E*Real.exp (-A*L) → total ≤ S*L^3*Real.exp (4*L) →
      rate*((8+4*score)*clip+4*Real.exp (-10*L)*score+
        (4*Real.exp (-10*L)+20*L*transfer*ref+4)*(Real.sqrt tail*Real.sqrt moment)+24*dropped*total) ≤
      Real.exp (-L) := by
  have h₀ : ∀ᶠ L : ℝ in atTop, (Q*(8+4*H)*P)*L^(11 : ℝ)*Real.exp (-((A-4)*L)) ≤ Real.exp (-(2*L)) :=
    eventually_poly_mul_exp_neg_le_exp (by linarith)
  have h₁ : ∀ᶠ L : ℝ in atTop, (4*Q*H)*L^(11 : ℝ)*Real.exp (-(6*L)) ≤ Real.exp (-(2*L)) :=
    eventually_poly_mul_exp_neg_le_exp (by norm_num)
  have h₂ : ∀ᶠ L : ℝ in atTop, (Q*(8+20*J*U)*Real.sqrt M)*L^(11 : ℝ)*
      Real.exp (10*L)*Real.sqrt (C*Real.exp (-(β*L^2))) ≤ Real.exp (-(2*L)) :=
    eventually_poly_mul_exp_sqrt_quadratic_le (by positivity) hβ hC
  have h₃ : ∀ᶠ L : ℝ in atTop, (24*Q*E*S)*L^(5 : ℝ)*Real.exp (-((A-8)*L)) ≤ Real.exp (-(2*L)) :=
    eventually_poly_mul_exp_neg_le_exp (by linarith)
  filter_upwards [h₀,h₁,h₂,h₃,eventually_ge_atTop (1 : ℝ),eventually_ge_atTop (Real.log 4)]
    with L hClip hEarly hTail hDropped hL hLog
  intro rate score moment transfer ref clip tail dropped total hrate hscore hmoment htransfer href hclip htail
    hdropped htotal hrate' hscore' hmoment' htransfer' href' hclip' htail' hdropped' htotal'
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hPow₉ : 1 ≤ L^9 := one_le_pow₀ hL
  have hPow₄ : 1 ≤ L^4 := one_le_pow₀ hL
  have hPow₁₁ : L ^ (11 : ℝ) = L ^ (11 : ℕ) := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  have hPow₅ : L ^ (5 : ℝ) = L ^ (5 : ℕ) := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  have hExp₀ : Real.exp (-10*L) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hExp₁ : 1 ≤ Real.exp (2*L) := Real.one_le_exp (by positivity)
  have hScore : 8+4*score ≤ (8+4*H)*L^9 := by
    have h := mul_le_mul_of_nonneg_left hscore' (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [h,hPow₉]
  have hTransfer : 4*Real.exp (-10*L)+20*L*transfer*ref+4 ≤ (8+20*J*U)*L^4*Real.exp (2*L) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left htransfer' (by positivity : 0 ≤ 20*L))
      href' href (by positivity)
    have hExp : 1 ≤ L^4*Real.exp (2*L) := one_le_mul_of_one_le_of_one_le hPow₄ hExp₁
    have hN := mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 8)
    nlinarith only [h,hN,hExp₀]
  have hMoment : Real.sqrt moment ≤ Real.sqrt M*L^5*Real.exp (4*L) := by
    refine (Real.sqrt_le_sqrt hmoment').trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg hM (pow_nonneg hL₀ _)),Real.sqrt_mul hM,← Real.exp_half]
    have hPow : Real.sqrt (L^10) = L^5 := by
      rw [show (10 : ℕ) = 5*2 by norm_num,pow_mul,Real.sqrt_sq (pow_nonneg hL₀ _)]
    rw [hPow,show 8*L/2 = 4*L by ring]
  have hRclip : rate*((8+4*score)*clip) ≤ Real.exp (-(2*L)) := by
    calc
      _ ≤ (Q*L^2*Real.exp (4*L))*(((8+4*H)*L^9)*(P*Real.exp (-A*L))) := by gcongr
      _ = (Q*(8+4*H)*P)*L^(11 : ℝ)*Real.exp (-((A-4)*L)) := by
        rw [hPow₁₁]
        rw [show -((A-4)*L) = 4*L+(-A*L) by ring,Real.exp_add]
        ring
      _ ≤ _ := hClip
  have hRearly : rate*(4*Real.exp (-10*L)*score) ≤ Real.exp (-(2*L)) := by
    calc
      _ ≤ (Q*L^2*Real.exp (4*L))*(4*Real.exp (-10*L)*(H*L^9)) := by gcongr
      _ = (4*Q*H)*L^(11 : ℝ)*Real.exp (-(6*L)) := by
        rw [hPow₁₁]
        rw [show -(6*L) = 4*L+(-10*L) by ring,Real.exp_add]
        ring
      _ ≤ _ := hEarly
  have hRtail : rate*((4*Real.exp (-10*L)+20*L*transfer*ref+4)*(Real.sqrt tail*Real.sqrt moment)) ≤
      Real.exp (-(2*L)) := by
    calc
      _ ≤ (Q*L^2*Real.exp (4*L))*(((8+20*J*U)*L^4*Real.exp (2*L))*
          (Real.sqrt (C*Real.exp (-(β*L^2)))*(Real.sqrt M*L^5*Real.exp (4*L)))) := by gcongr
      _ = (Q*(8+20*J*U)*Real.sqrt M)*L^(11 : ℝ)*Real.exp (10*L)*
          Real.sqrt (C*Real.exp (-(β*L^2))) := by
        rw [hPow₁₁]
        rw [show 10*L = 4*L+(2*L+4*L) by ring,Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := hTail
  have hRdrop : rate*(24*dropped*total) ≤ Real.exp (-(2*L)) := by
    calc
      _ ≤ (Q*L^2*Real.exp (4*L))*(24*(E*Real.exp (-A*L))*(S*L^3*Real.exp (4*L))) := by gcongr
      _ = (24*Q*E*S)*L^(5 : ℝ)*Real.exp (-((A-8)*L)) := by
        rw [hPow₅]
        rw [show -((A-8)*L) = 4*L+(-A*L+4*L) by ring,Real.exp_add,Real.exp_add]
        ring
      _ ≤ _ := hDropped
  have hFour : 4*Real.exp (-(2*L)) ≤ Real.exp (-L) := by
    rw [show -(2*L) = -L + -L by ring,Real.exp_add]
    have h := Real.exp_le_exp.mpr hLog
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
    calc
      _ ≤ (Real.exp L)*(Real.exp (-L)*Real.exp (-L)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.exp (-L) := by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  refine le_trans ?_ hFour
  linarith only [hRclip,hRearly,hRtail,hRdrop]

theorem eventually_physicalPoisson_uncovered_error_le {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℝ}, c*Real.exp (-L) ≤ r →
      2*((11*(1/(B*r/16)))^4*Real.exp (-((B/8)^4*L^2))) ≤ Real.exp (-L) := by
  let C := 2*((176/B)/c)^4
  let β := (B/8)^4
  have hC : 0 ≤ C := by unfold C; positivity
  have hβ : 0 < 2*β := by unfold β; positivity
  have h := eventually_poly_mul_exp_sqrt_quadratic_le (C := C) (p := 0) hC hβ
    (M := 1) zero_le_one (d := 4) (η := 1)
  filter_upwards [h] with L hL
  intro r hr
  have hLo : 0 < c*Real.exp (-L) := mul_pos hc (Real.exp_pos _)
  have hr₀ : 0 < r := hLo.trans_le hr
  have hInv : r⁻¹ ≤ c⁻¹*Real.exp L := by
    have h' := inv_anti₀ hLo hr
    rw [mul_inv,← Real.exp_neg,neg_neg] at h'
    exact h'
  have hPow : (176/B*r⁻¹)^4 ≤ ((176/B)*c⁻¹*Real.exp L)^4 := by
    rw [mul_assoc (176/B)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hInv (by positivity)) _
  have hEq : 11*(1/(B*r/16)) = 176/B*r⁻¹ := by
    field_simp [hB.ne',hr₀.ne']
    ring
  have hSqrt : Real.sqrt (1*Real.exp (-((2*β)*L^2))) = Real.exp (-(β*L^2)) := by
    rw [one_mul,← Real.exp_half]
    congr 1 <;> ring
  rw [Real.rpow_zero,mul_one,hSqrt,one_mul] at hL
  calc
    _ = 2*((176/B*r⁻¹)^4*Real.exp (-(β*L^2))) := by rw [hEq]
    _ ≤ 2*(((176/B)*c⁻¹*Real.exp L)^4*Real.exp (-(β*L^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow (Real.exp_nonneg _)) (by norm_num)
    _ = C*Real.exp (4*L)*Real.exp (-(β*L^2)) := by
      rw [mul_pow,← Real.exp_nat_mul]
      change 2*(((176/B)*c⁻¹)^4*Real.exp (4*L)*Real.exp (-(β*L^2))) = _
      unfold C
      rw [div_eq_mul_inv (176/B)]
      ring
    _ ≤ _ := hL

end
end FixedMass
