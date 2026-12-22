import FixedMass.PhysicalCoarseBoxSizes

/-! A larger box works with the exact dependence radius. At relative
cut L⁻²⁰ we use a side of order L³ and a strip of order L. The fraction
of strip cells is at most a constant times L⁻². -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass Filter
open scoped Topology
set_option maxHeartbeats 550000

structure Tiling (L r ρ D C : ℝ) where
  n : ℕ
  m : ℕ
  s : ℕ
  boxes : 0 < n
  side : 0 < m
  inside : 2*s ≤ m
  low : ρ/2 ≤ 1/((n*m:ℕ):ℝ)
  high : 1/((n*m:ℕ):ℝ) ≤ ρ
  narrow : 1/(n:ℝ) ≤ r
  reach : D ≤ (s:ℝ)/((n*m:ℕ):ℝ)
  width : D ≤ 1/(n:ℝ)
  amplitude : (m:ℝ) ≤ 2*L^3
  fraction : (s:ℝ)/(m:ℝ) ≤ (2*C+1)*L^(-2:ℝ)

theorem tilings {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ {r ρ D : ℝ}, 0 < r → r ≤ 1 → ρ = L^(-20:ℝ)*r →
      0 ≤ D → D ≤ C*L*ρ → Nonempty (Tiling L r ρ D C) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*C+2)]
    with L h₂ hcL r ρ D hr hr' hρ hd hu
  have hL : 1 ≤ L := by linarith only [h₂]
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < ρ := by rw [hρ]; positivity
  let m := ⌈L^3⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hlo : L^3 ≤ (m:ℝ) := Nat.le_ceil _
  have hhi : (m:ℝ) ≤ 2*L^3 := by
    have h := (Nat.ceil_lt_add_one (show 0 ≤ L^3 by positivity)).le
    linarith only [h,one_le_pow₀ (n := 3) hL]
  have hfit : (m:ℝ)*ρ ≤ r := by
    rw [hρ,← mul_assoc]
    refine mul_le_of_le_one_left hr.le ?_
    have h : (m:ℝ) ≤ L^(20:ℝ) := calc
      _ ≤ 2*L^3 := hhi
      _ ≤ L*L^3 := mul_le_mul_of_nonneg_right h₂ (by positivity)
      _ = L^(4:ℝ) := by
        rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]; ring
      _ ≤ L^(20:ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    rw [Real.rpow_neg hl.le,← div_eq_mul_inv]
    exact (div_le_one (by positivity : 0 < L^(20:ℝ))).mpr h
  have hD : 2*(D/ρ)+1 ≤ (2*C+1)*L := by
    linarith only [(div_le_iff₀ hp).mpr hu,hL]
  have hstrip : 2*(2*(D/ρ)+1) ≤ (m:ℝ) := calc
    _ ≤ 2*((2*C+1)*L) := mul_le_mul_of_nonneg_left hD (by norm_num)
    _ = (4*C+2)*L := by ring
    _ ≤ L*L := mul_le_mul_of_nonneg_right hcL hl.le
    _ ≤ L^3 := by rw [← sq]; exact pow_le_pow_right₀ hL (by decide)
    _ ≤ _ := hlo
  obtain ⟨n,s,hn,h₁,h₂',h₃,h₄,h₅,h₆⟩ :=
    exists_periodic_coarse_box_sizes hm hp (hfit.trans hr') hd hstrip
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hnw : 1/(n:ℝ) ≤ r := by
    have he : 1/(n:ℝ) = (m:ℝ)*(1/((n*m:ℕ):ℝ)) := by push_cast; field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_left h₂' hm'.le).trans hfit
  refine ⟨⟨n,m,s,hn,hm,h₅,h₁,h₂',hnw,h₃,h₆,hhi,?_⟩⟩
  refine (div_le_div_of_nonneg_right (h₄.trans hD) hm'.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ (2*C+1)*L)
    (by positivity : 0 < L^3) hlo).trans_eq ?_
  rw [Real.rpow_neg hl.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  ring

end Critical.Shield.Alarm
