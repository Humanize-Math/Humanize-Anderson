import FixedMass.PhysicalHeatFirstDifferenceKernel
import FixedMass.PhysicalSmallThresholdGrid

/-! The physical modulus of the heat-smoothed kernel transfers the weighted
rough test to the nearby deterministic grid. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem physicalRoughKernelEnvelope_le_nearby
    {t r H e C D : ℝ} (ht : 0 < t) (hr : 0 < r) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (V : UnitTorusOperator) (x y x' y' : UnitTorus)
    (hSep : dist x y/r ≤ H) (hClose : dist x x'/r+dist y y'/r ≤ e)
    (hBound : r^6*‖physicalHeatSmoothedKernel ht V (x',y')‖ ≤ C)
    (hMod : r^6*‖physicalHeatSmoothedKernel ht V (x',y')-physicalHeatSmoothedKernel ht V (x,y)‖ ≤ D*e) :
    physicalRoughKernelEnvelope ht r V x y ≤ physicalRoughKernelEnvelope ht r V x' y'+
      (D+16*C)*(1+H+e)^16*e := by
  let a := 1+dist x y/r
  let b := 1+dist x' y'/r
  let A := physicalHeatSmoothedKernel ht V (x,y)
  let B := physicalHeatSmoothedKernel ht V (x',y')
  let W := 1+H+e
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hW : 1 ≤ W := by dsimp only [W]; linarith only [hH,he]
  have hΔ : |a-b| ≤ e := by
    dsimp only [a,b]
    rw [add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_nonneg hr.le]
    have h : |dist x y-dist x' y'| ≤ dist x x'+dist y y' := by
      simpa only [Real.dist_eq] using dist_dist_dist_le x y x' y'
    exact (div_le_div_of_nonneg_right h hr.le).trans (by rwa [add_div])
  have haW : a ≤ W := by dsimp only [a,W]; linarith only [hSep,he]
  have hbW : b ≤ W := by
    have hΔ' := (abs_le.mp hΔ).1
    dsimp only [a,b,W] at *
    linarith only [hSep,hΔ']
  have hPow (q : ℝ) (hq : 0 ≤ q) (hqW : q ≤ W) : q^16 ≤ W^16 := pow_le_pow_left₀ hq hqW 16
  have hΔpow : a^16-b^16 ≤ 16*W^16*e := by
    have h := abs_pow_sub_pow_le (a := a) (b := b) (n := 16)
    rw [abs_of_nonneg ha,abs_of_nonneg hb] at h
    have hP : max a b ^ (16-1:ℕ) ≤ W^16 :=
      (pow_le_pow_left₀ (ha.trans (le_max_left _ _)) (max_le haW hbW) _).trans
        (pow_le_pow_right₀ hW (by norm_num))
    have hP' : |a-b| * 16*max a b^(16-1:ℕ) ≤ (e*16)*W^16 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hΔ (by norm_num)) hP
        (pow_nonneg (ha.trans (le_max_left _ _)) _) (by positivity)
    exact (le_abs_self _).trans (h.trans (hP'.trans_eq (by ac_rfl)))
  have hNorm : r^6*(‖A‖-‖B‖) ≤ D*e := by
    have h := (le_abs_self (‖A‖-‖B‖)).trans (abs_norm_sub_norm_le A B)
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by simpa only [norm_sub_rev] using hMod)
  have hB : 0 ≤ r^6*‖B‖ := by positivity
  have hDom : (16*W^16*e)*(r^6*‖B‖) ≤ (16*W^16*e)*C :=
    mul_le_mul_of_nonneg_left hBound (by positivity)
  have hCore : a^16*(r^6*(‖A‖-‖B‖)) ≤ W^16*(D*e) :=
    (mul_le_mul_of_nonneg_left hNorm (pow_nonneg ha _)).trans
      (mul_le_mul_of_nonneg_right (hPow a ha haW) (mul_nonneg hD he))
  change r^6*a^16*‖A‖ ≤ r^6*b^16*‖B‖+(D+16*C)*W^16*e
  calc
    _ = r^6*b^16*‖B‖+a^16*(r^6*(‖A‖-‖B‖))+(a^16-b^16)*(r^6*‖B‖) := by ring
    _ ≤ (r^6*b^16*‖B‖+W^16*(D*e))+(16*W^16*e)*C :=
      add_le_add (add_le_add_left hCore _) ((mul_le_mul_of_nonneg_right hΔpow hB).trans hDom)
    _ = _ := by generalize W^16 = T; ring

set_option maxHeartbeats 850000 in
theorem eventually_physicalSmallThreshold_grid_spacing {B C strength : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hstrength : 0 < strength) :
    ∀ᶠ L : ℝ in atTop, ∀ {k₀ : ℕ} {z : ℝ},
      1 ≤ k₀ → roughThreshold strength L k₀ ≤ z → z ≤ 1 →
      C*(1+B*(1+|Real.log z|)+2/L^3)^16*(2/L^3) ≤ z/4 := by
  let A := 1+|Real.log (1:ℝ)|+20+|Real.log strength|+1/2
  let G := 8*C*(3+B*A)^16/strength
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hLim := (tendsto_coarse_logPower_mul_rpow 16 (show (1:ℝ)/4 ≤ 2 by norm_num)).const_mul G
  have hLim' : Tendsto (fun L : ℝ ↦ G*((1+Real.log L)^16/L^2)) atTop (𝓝 0) := by
    rw [mul_zero] at hLim
    refine hLim.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hNonneg := zero_le_one.trans hL
    rw [Real.rpow_neg hNonneg,Real.rpow_two,div_eq_mul_inv]
  filter_upwards [hLim'.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one)),eventually_ge_atTop (1:ℝ)] with L hG' hL
  intro k₀ z hk₀ hz hz₁
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog₀ := Real.log_nonneg hL
  have hq : (1:ℝ)*L^(-(20:ℝ)) ≤ 1 := by rw [one_mul]; exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hLog : 1+|Real.log z| ≤ A*(1+Real.log L) := by
    simpa only [A,Real.log_one,abs_zero,add_zero] using
      nonlinear_schedule_logBudget_le hL (show (0:ℝ) < 1 from zero_lt_one) hstrength hq
        (show (1:ℝ) ≤ 1 from le_rfl) hk₀ hz hz₁
  have hS : 2/L^3 ≤ (2:ℝ) := div_le_self (by norm_num) (one_le_pow₀ hL)
  have hW : 1+B*(1+|Real.log z|)+2/L^3 ≤ (3+B*A)*(1+Real.log L) := by
    have h := mul_le_mul_of_nonneg_left hLog hB
    calc
      _ = (1+2/L^3)+B*(1+|Real.log z|) := by ac_rfl
      _ ≤ 3+B*(A*(1+Real.log L)) := by
        have h₃ : 1+2/L^3 ≤ (3:ℝ) := (add_le_add_left hS 1).trans_eq (by norm_num)
        exact add_le_add h₃ h
      _ ≤ 3*(1+Real.log L)+B*(A*(1+Real.log L)) :=
        add_le_add_right (le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right hLog₀)) _
      _ = _ := by ring
  have hZ : strength/L ≤ z := by
    have hLr : L^(-(1:ℝ)) ≤ L^(-(1/2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have h := mul_le_mul_of_nonneg_left hLr hstrength.le
    rw [Real.rpow_neg (zero_le_one.trans hL),Real.rpow_one,← div_eq_mul_inv] at h
    refine h.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n := k₀)
      (by linarith only [hLog₀] : 1 ≤ 1+Real.log L))).trans ?_)
    simpa only [roughThreshold,show -(1/2:ℝ) = -1/2 by ring] using hz
  change G*((1+Real.log L)^16/L^2) < 1 at hG'
  calc
    _ ≤ C*((3+B*A)*(1+Real.log L))^16*(2/L^3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hW 16) hC) (by positivity)
    _ = (strength/L/4)*(G*((1+Real.log L)^16/L^2)) := by
      dsimp only [G]
      rw [mul_pow]
      generalize (3+B*A)^16 = U
      generalize (1+Real.log L)^16 = V
      field_simp [hL₀.ne',hstrength.ne'] <;> ring
    _ ≤ strength/L/4 := mul_le_of_le_one_right (by positivity) hG'.le
    _ ≤ _ := div_le_div_of_nonneg_right hZ (by norm_num)

end FixedMass
