import FixedMass.PhysicalNonlinearScheduleGeometry
import FixedMass.NonlinearScheduleRemainder

/-! The two scalar regimes and polynomial-net union budget in §5.2. -/

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace FixedMass

theorem eventually_nonlinear_polynomial_net_le_exp {strength K κ : ℝ} (hstrength : 0 < strength)
    (hK : 0 ≤ K) (hκ : 0 < κ) (p : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {k₀ : ℕ} {z : ℝ}, 1 ≤ k₀ → roughThreshold strength L k₀ ≤ z →
      K*L^p ≤ Real.exp (κ*L*z^2) := by
  let C := max K 1
  have hC₁ : 1 ≤ C := le_max_right _ _
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  let D := Real.log C+(p:ℝ)
  let A := κ*strength^2
  have hA : 0 < A := mul_pos hκ (sq_pos_of_pos hstrength)
  have hD : 0 ≤ D := add_nonneg (Real.log_nonneg hC₁) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop (eventually_ge_atTop (D/A))] with L hL hLogLarge
  intro k₀ z hk₀ hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let u := 1+Real.log L
  have hu : 1 ≤ u := le_add_of_nonneg_right (Real.log_nonneg hL)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hZq : strength*L^(-(1/2:ℝ))*u ≤ z := by
    refine (mul_le_mul_of_nonneg_left (le_self_pow₀ hu (Nat.ne_of_gt hk₀)) (by positivity)).trans ?_
    simpa only [u,roughThreshold,show -(1/2:ℝ) = -1/2 by ring] using hz
  have hZ2 := pow_le_pow_left₀ (show 0 ≤ strength*L^(-(1/2:ℝ))*u by positivity) hZq 2
  have hMic : (L^(-(1/2:ℝ)))^2 = L⁻¹ := by
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num [Real.rpow_neg_one]
  have hScale : strength^2*u^2 ≤ L*z^2 := by
    rw [mul_pow,mul_pow,hMic] at hZ2
    have h := mul_le_mul_of_nonneg_left hZ2 hL₀.le
    refine (le_of_eq ?_).trans h
    field_simp [hL₀.ne']
  have hDL : D ≤ A*u := by
    have h := (div_le_iff₀ hA).1 hLogLarge
    exact h.trans ((mul_le_mul_of_nonneg_right (show Real.log L ≤ u by dsimp only [u]; linarith) hA.le).trans_eq (mul_comm _ _))
  have hExp : Real.log C+(p:ℝ)*Real.log L ≤ κ*L*z^2 := by
    have hU := mul_le_mul_of_nonneg_right hDL hu₀
    have hBig := mul_le_mul_of_nonneg_left hScale hκ.le
    have hLogC := Real.log_nonneg hC₁
    have hMul := mul_nonneg hLogC (Real.log_nonneg hL)
    dsimp only [u,D,A] at hU hBig
    nlinarith only [hU,hBig,hMul,Nat.cast_nonneg (α := ℝ) p]
  calc
    _ ≤ C*L^p := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = Real.exp (Real.log C+(p:ℝ)*Real.log L) := by
      rw [Real.exp_add,Real.exp_log hC,Real.exp_nat_mul,Real.exp_log hL₀]
    _ ≤ _ := Real.exp_le_exp.mpr hExp

theorem tendsto_nonlinear_small_endpoint_envelope {ι : Type*} {l : Filter ι} (L η : ι → ℝ)
    (hL : Tendsto L l atTop) (hη : Tendsto η l (𝓝[>] (0:ℝ))) (p : ℕ) :
    Tendsto (fun i ↦ (1+Real.log (L i))^p/Real.sqrt (L i)+η i^2*(1+|Real.log (η i)|)^4) l (𝓝 0) := by
  have h₀ := (tendsto_coarse_logPower_mul_rpow p (show (1:ℝ)/4 ≤ 1/2 by norm_num)).comp hL
  have hEq : (fun i ↦ (1+Real.log (L i))^p*(L i)^(-(1/2:ℝ))) =ᶠ[l]
      (fun i ↦ (1+Real.log (L i))^p/Real.sqrt (L i)) := by
    filter_upwards [hL (eventually_ge_atTop (0:ℝ))] with i hi
    simp only [Real.sqrt_eq_rpow,Real.rpow_neg (show 0 ≤ L i from hi),div_eq_mul_inv]
  have h₁ := (hη.mono_right nhdsWithin_le_nhds).mul ((tendsto_mul_nonlinear_small_log_power 4).comp hη)
  have h : Tendsto (fun i ↦ (1+Real.log (L i))^p/Real.sqrt (L i)+η i*(η i*(1+|Real.log (η i)|)^4))
      l (𝓝 (0+0*0)) := (h₀.congr' hEq).add h₁
  simpa only [zero_mul,add_zero,← mul_assoc,← pow_two,zero_pow (by decide : (2:ℕ) ≠ 0)] using h

end FixedMass
