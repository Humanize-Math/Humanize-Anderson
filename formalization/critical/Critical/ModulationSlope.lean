import Critical.LoopTensor
import Critical.LoopPairs
open Critical.Trajectory.FirstContact.Outer

/-! First-order heat-kernel shifts use the actual interpolating
symbol. Ellipticity bounds its derivative at every real translate. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open PAM4D FixedMass Modes MeasureTheory Set
set_option maxHeartbeats 160000
variable {x A B t τ : ℝ} {Q : KineticMatrix}
local notation "I" => Grid 4

theorem heat_step (ht : 0 ≤ t) (hu : B ≤ 256*t)
    (h : ∀ u, 0 ≤ poly x A B u) :
    |Real.exp (-poly x A B 1) - Real.exp (-poly x A B 0)| ≤ 128*Real.sqrt t := by
  have hh (u : ℝ) : |-slope A B u*Real.exp (-poly x A B u)| ≤ 128*Real.sqrt t := by
    have hs : slope A B u ^ 2 ≤ 4*B*poly x A B u := by
      apply discriminant
      intro z
      convert h (u+z) using 1
      unfold poly slope
      ring
    have ha := h u
    have hl : |slope A B u| ≤ 32*Real.sqrt t*(1+poly x A B u)^2 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ht]
      have h₁ : poly x A B u ≤ ((1+poly x A B u)^2)^2 :=
        (show _ ≤ (1+poly x A B u)^2 by nlinarith only [ha,sq_nonneg (poly x A B u)]).trans
          (by nlinarith only [ha,sq_nonneg (poly x A B u),
            sq_nonneg ((1+poly x A B u)^2-1)])
      linarith only [hs,mul_le_mul_of_nonneg_right hu ha,mul_le_mul_of_nonneg_left h₁ ht]
    rw [abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left (envelope ha) (Real.sqrt_nonneg t)]
  have he : ‖Real.exp (-poly x A B 1) - Real.exp (-poly x A B 0)‖ ≤
      128*Real.sqrt t*‖(1:ℝ)-0‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (heat_deriv x A B u).differentiableAt)
      (fun u _ => by rw [(heat_deriv x A B u).deriv,Real.norm_eq_abs]; exact hh u) trivial trivial
  simpa only [Real.norm_eq_abs,sub_zero,abs_one,mul_one] using he

theorem green_step (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8)) (j : I) {d : I}
    (hd : squareSum (periodicFrequency 1 d) ≤ 128) :
    |greenAt Q τ (d+j) - greenAt Q τ j| ≤ 128*Real.sqrt τ*τ := by
  have hp (k : I) : 0 < matrixSymbol Q k := (matrixHeat Q hQ).pos k
  have hc (k : I) : IntervalIntegrable (fun t => freeHeatSymbol t (matrixSymbol Q k)) volume 0 τ :=
    Continuous.intervalIntegrable (by unfold freeHeatSymbol;fun_prop) _ _
  unfold greenAt
  rw [← heat_time (hp (d+j)),← heat_time (hp j),← intervalIntegral.integral_sub (hc _) (hc _)]
  refine integrate ht fun t hs => ?_
  let v := periodicFrequency 1 j
  let w := periodicFrequency 1 d
  have hh : matrixForm Q w ≤ 256 := by
    change squareSum w ≤ 128 at hd
    linarith only [(hQ.elliptic w).2,hd]
  have h := heat_step (x := t*(1+matrixForm Q v)) (A := t*linear Q v w)
    hs.1 (show t*matrixForm Q w ≤ 256*t by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hh hs.1)
    (fun u => by
      rw [interpolate]
      exact mul_nonneg hs.1 (by linarith only [(hQ.elliptic (v+u • w)).1,squareSum_nonneg (v+u • w)]))
  have he : v+(1:ℝ) • w = periodicFrequency 1 (d+j) := by
    ext a
    simp [v,w,periodicFrequency,gridPoint,mul_add,add_comm]
  rw [interpolate,interpolate,he,zero_smul,add_zero] at h
  simp only [matrixSymbol,freeHeatSymbol,neg_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (by norm_num))

end Critical.TwoLoop.Return.Difference
