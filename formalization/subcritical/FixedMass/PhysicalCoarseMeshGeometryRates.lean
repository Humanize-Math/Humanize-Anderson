import FixedMass.PhysicalCoarseBoxSizes
import FixedMass.PhysicalCoarseMeshRates

/-! Selecting the actual admissible equal mesh from the v9 logarithmic
conditioning radius and the microscopic cutoff ratio. -/

open Filter Function
open scoped Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000 in
theorem eventually_exists_periodic_coarse_box_sizes_log
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∀ᶠ L : ℝ in atTop, ∀ {r ρ η : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20 : ℝ)*r →
      0 ≤ η → η ≤ (D*Real.log L+A)*ρ →
      let m := ⌈L^2⌉₊
      ∃ n s : ℕ, 0 < n ∧ 0 < m ∧ 2*s ≤ m ∧ ρ/2 ≤ 1/((n*m : ℕ) : ℝ) ∧
        1/((n*m : ℕ) : ℝ) ≤ ρ ∧ 1/(n : ℝ) ≤ r ∧
        η ≤ (s : ℝ)/((n*m : ℕ) : ℝ) ∧ η ≤ 1/(n : ℝ) ∧
        (s : ℝ)/(m : ℝ) ≤ (2*D+2*A+1)*(1+Real.log L)*L^(-2 : ℝ) := by
  have hFitLim := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 18 by norm_num)).const_mul 2
  rw [mul_zero] at hFitLim
  have hStripLim := (tendsto_coarse_logPower_mul_rpow 1 (show (1 : ℝ)/4 ≤ 2 by norm_num)).const_mul (2*(2*D+2*A+1))
  rw [mul_zero] at hStripLim
  filter_upwards [eventually_ge_atTop (1 : ℝ),hFitLim.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    hStripLim.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with L hL hFitLim hStripLim
  intro r ρ η hr hr₁ hρ hη hReach m
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLog := Real.log_nonneg hL
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  have hm : 0 < m := Nat.ceil_pos.mpr (sq_pos_of_pos hL₀)
  have hmUpper : (m : ℝ) ≤ 2*L^2 := by
    have h := (Nat.ceil_lt_add_one (sq_nonneg L)).le
    linarith only [h,one_le_pow₀ (n := 2) hL]
  have hScale : (2*L^2)*L^(-20 : ℝ) = 2*L^(-18 : ℝ) := by
    rw [mul_assoc,← Real.rpow_natCast L 2,← Real.rpow_add hL₀]
    congr 2
    norm_num
  have hFitRatio : (m : ℝ)*L^(-20 : ℝ) ≤ 1 :=
    ((mul_le_mul_of_nonneg_right hmUpper (by positivity)).trans_eq hScale).trans hFitLim
  have hFit₀ : (m : ℝ)*ρ ≤ r := by
    rw [hρ,← mul_assoc]
    exact mul_le_of_le_one_left hr.le hFitRatio
  have hStrip₀ : (2*D+2*A+1)*(1+Real.log L) ≤ (1/2)*L^2 := by
    have h : (2*(2*D+2*A+1))*((1+Real.log L)*L^(-2 : ℝ)) ≤ 1 := by
      simpa only [pow_one] using hStripLim
    rw [Real.rpow_neg hL₀.le,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast,← mul_assoc,← div_eq_mul_inv] at h
    have h' := (div_le_iff₀ (sq_pos_of_pos hL₀)).mp h
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      _ = 2*((2*D+2*A+1)*(1+Real.log L)) := mul_comm _ _
      _ ≤ _ := by simpa only [one_mul,mul_assoc] using h'
  have hS : 2*(η/ρ)+1 ≤ (2*D+2*A+1)*(1+Real.log L) := by
    have h := (div_le_iff₀ hρ₀).2 hReach
    nlinarith only [h,mul_nonneg hA hLog,hD,hLog]
  have hStrip : 2*(2*(η/ρ)+1) ≤ (m : ℝ) := by
    have h := hS.trans hStrip₀
    have hm' : L^2 ≤ (m : ℝ) := Nat.le_ceil _
    linarith only [h,hm']
  obtain ⟨n,s,hn,hNₗ,hNᵤ,hsₗ,hsᵤ,hs₂,hFit⟩ :=
    exists_periodic_coarse_box_sizes hm hρ₀ (hFit₀.trans hr₁) hη hStrip
  have hBox : 1/(n : ℝ) ≤ r := by
    have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
    have hEq : 1/(n : ℝ) = (m : ℝ)*(1/((n*m : ℕ) : ℝ)) := by
      push_cast
      field_simp [hn₀.ne',hm₀.ne']
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hNᵤ hm₀.le).trans hFit₀
  exact ⟨n,s,hn,hm,hs₂,hNₗ,hNᵤ,hBox,hsₗ,hFit,coarse_mesh_strip_rate hL (hsᵤ.trans hS)⟩

end FixedMass
