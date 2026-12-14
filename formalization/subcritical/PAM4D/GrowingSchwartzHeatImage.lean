import PAM4D.GrowingHeatCenter
import PAM4D.HeatImages
import PAM4D.PeriodLiftReindex

/-! Polynomially weighted Euclidean image bounds for the affine heat center. -/

open Filter Function MeasureTheory Set
open scoped Classical SchwartzMap Topology

noncomputable section
namespace PAM4D

private theorem endpoint_sub_norm_le_join (x y : Coordinates 4) :
    ‖x-y‖ ≤ 2*‖periodLiftEndpointJoin ℝ (x,y)‖ := by
  have hx : ‖x‖ ≤ ‖periodLiftEndpointJoin ℝ (x,y)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa only [periodLiftEndpointJoin_castAdd] using
      norm_le_pi_norm (periodLiftEndpointJoin ℝ (x,y)) (Fin.castAdd 4 j)
  have hy : ‖y‖ ≤ ‖periodLiftEndpointJoin ℝ (x,y)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    simpa only [periodLiftEndpointJoin_natAdd] using
      norm_le_pi_norm (periodLiftEndpointJoin ℝ (x,y)) (Fin.natAdd 4 j)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem gaussian_image_exp_le_inverse_eighth {T L : ℝ} (hT : 0 < T) (hL : 0 < L) :
    Real.exp (-(L^2)/(32*T)) ≤ (24*(32*T)^4)/L^8 := by
  let a := L^2/(32*T)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h := Real.pow_div_factorial_le_exp a ha 4
  have hA : L^8/(24*(32*T)^4) ≤ Real.exp a := by
    convert h using 1
    norm_num [a,Nat.factorial,div_pow]
    ring
  rw [show -(L^2)/(32*T) = -a by dsimp [a]; ring,Real.exp_neg]
  have hC : 0 < 24*(32*T)^4 := by positivity
  have hP : 0 < L^8 := by positivity
  have h' := (inv_le_inv₀ (Real.exp_pos a) (div_pos hP hC)).mpr hA
  rwa [inv_div] at h'

private theorem periodHeat4Real_sub_euclidean_bound_on_window {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L t : ℝ}, 1 ≤ L → t ∈ Icc τ T →
      ∀ z, |periodHeat4Real L t z-euclideanHeat4 t z| ≤ B := by
  obtain ⟨A,hA,hHeat⟩ := periodHeat4Real_uniform
  refine ⟨A*(τ⁻¹^2+1)+((4*Real.pi*τ)^2)⁻¹,by positivity,?_⟩
  intro L t hL ht z
  have ht₀ := hτ.trans_le ht.1
  have hInv : t⁻¹^2 ≤ τ⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) (inv_anti₀ hτ ht.1) 2
  have hLinv : L⁻¹^4 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL)
  have hPer := (hHeat (zero_lt_one.trans_le hL) ht₀ z).trans (mul_le_mul_of_nonneg_left (add_le_add hInv hLinv) hA)
  have hEuc : euclideanHeat4 t z ≤ ((4*Real.pi*τ)^2)⁻¹ := by
    unfold euclideanHeat4
    have hExp : Real.exp (-squareSum z/(4*t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (squareSum_nonneg _)) (by positivity))
    have hA₀ : 0 < (4*Real.pi*τ)^2 := by positivity
    have hA₁ : (4*Real.pi*τ)^2 ≤ (4*Real.pi*t)^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ht.1 (by positivity)) 2
    exact (mul_le_of_le_one_right (by positivity) hExp).trans (inv_anti₀ hA₀ hA₁)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (periodHeat4Real_nonneg _ _ _),abs_of_nonneg (euclideanHeat4_nonneg _ _)]
  exact add_le_add hPer hEuc

set_option maxHeartbeats 850000 in
/-- The Gaussian image error on a positive compact heat-time window.
The polynomial endpoint weight permits integrating against any Schwartz
spatial multiplier. -/
theorem periodHeat4Real_sub_euclidean_eighth {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L t : ℝ}, 1 ≤ L → 2*Real.sqrt T ≤ L → t ∈ Icc τ T →
      ∀ x y : Coordinates 4,
      |periodHeat4Real L t (x-y)-euclideanHeat4 t (x-y)| ≤
        C/L^8*(1+‖periodLiftEndpointJoin ℝ (x,y)‖^8) := by
  obtain ⟨A,hA,hLoc⟩ := periodHeat4Real_local_image_error_scaled
  obtain ⟨B,hB,hAll⟩ := periodHeat4Real_sub_euclidean_bound_on_window hτ hT
  let C₁ := A*τ⁻¹^2*(24*(32*T)^4)
  let C₂ := B*4^8
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro L t hL hS ht x y
  have hLp := zero_lt_one.trans_le hL
  have ht₀ := hτ.trans_le ht.1
  let u := periodLiftEndpointJoin ℝ (x,y)
  by_cases hx : ‖x-y‖ ≤ L/2
  · have hs : 2*Real.sqrt t ≤ L := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by norm_num)).trans hS
    have hImg := hLoc ht₀ hs (x-y) hx
    have hExp : Real.exp (-L^2/(32*t)) ≤ (24*(32*T)^4)/L^8 := by
      refine (Real.exp_le_exp.mpr ?_).trans (gaussian_image_exp_le_inverse_eighth hT hLp)
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg L) (by positivity : 0 < 32*t)
        (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
    have hSmall : |periodHeat4Real L t (x-y)-euclideanHeat4 t (x-y)| ≤ C₁/L^8 := by
      have hInv : t⁻¹^2 ≤ τ⁻¹^2 := pow_le_pow_left₀ (inv_nonneg.mpr ht₀.le) (inv_anti₀ hτ ht.1) 2
      have h' := mul_le_mul_of_nonneg_left hImg (show 0 ≤ t⁻¹^2 by positivity)
      rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ ht₀.ne',one_pow,one_mul] at h'
      refine h'.trans ?_
      calc
        _ ≤ τ⁻¹^2*(A*((24*(32*T)^4)/L^8)) := by gcongr
        _ = C₁/L^8 := by unfold C₁; ring
    refine hSmall.trans ?_
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC₂) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hU : L ≤ 4*‖u‖ := by linarith only [lt_of_not_ge hx,endpoint_sub_norm_le_join x y]
    have hUL : 1 ≤ 4*‖u‖/L := (le_div_iff₀ hLp).mpr (by simpa using hU)
    have hPow : 1 ≤ (4*‖u‖/L)^8 := one_le_pow₀ hUL
    refine (hAll hL ht (x-y)).trans ?_
    calc
      B ≤ B*(4*‖u‖/L)^8 := le_mul_of_one_le_right hB hPow
      _ = C₂/L^8*‖u‖^8 := by unfold C₂; rw [div_pow,mul_pow]; ring
      _ ≤ (C₁+C₂)/L^8*(1+‖u‖^8) :=
        mul_le_mul (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC₁) (by positivity))
          (le_add_of_nonneg_left (by norm_num)) (by positivity) (by positivity)

end PAM4D
