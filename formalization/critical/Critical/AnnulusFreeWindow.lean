import Critical.AnnulusFreeBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A logarithmic locality window fits inside the physical annulus.
All costs here are independent of the number of grid cells. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open Filter Topology
set_option maxHeartbeats 390000

def allowance (N θ : ℝ) := N^(θ/128)
def depth (N C : ℝ) := ⌈2*(C*Real.log N)⌉₊

structure Clearance (N θ C : ℝ) (n L : ℕ) : Prop where
  positive : 0 < N
  large : 4096 ≤ allowance N θ
  tile : tileCost ≤ allowance N θ
  palette : colours (depth N C) ≤ allowance N θ
  annular : 0 < L
  width : 0 < C*Real.log N/n
  small : C*Real.log N/n ≤ 1
  separation : 6*(C*Real.log N/n) ≤ (L:ℝ)/n
  distance : 2*(C*Real.log N/n) ≤ (depth N C:ℝ)/n
  price : (size L)⁻¹ ≤ 4*(N^θ)⁻¹

variable {N θ C : ℝ}

theorem eventual_clearance (ht : 0 < θ) (hc : 0 < C) :
    ∀ᶠ N in atTop, ∀ {n L : ℕ}, N^(θ/2)/3 ≤ (L:ℝ) → 4*L ≤ n → Clearance N θ C n L := by
  have ha := (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually
    (eventually_ge_atTop (max 4096 tileCost))
  have hk := (isLittleO_log_rpow_atTop (show 0 < θ/256 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1/(4*C+3) by positivity))
  have hs := (isLittleO_log_rpow_atTop (show 0 < θ/2 by positivity)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ)<1/(18*C) by positivity))
  filter_upwards [ha,hk,hs,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (1:ℝ)] with N h h₁ h₂ h₃ h₄
  have hn : 0 < N := by linarith
  have h₅ : 0 < C*Real.log N := mul_pos hc (by linarith)
  have hc' : (4*C+3)*Real.log N ≤ N^(θ/256) := by
    have hh := (div_le_div_iff₀ (by positivity : 0 < N^(θ/256))
      (show 0 < 4*C+3 by positivity)).mp h₁
    linarith only [hh]
  intro n L hl hm
  have hl' : 0 < L := by
    exact_mod_cast (show (0:ℝ)<L from lt_of_lt_of_le (by positivity) hl)
  have hm' : (4:ℝ)*L ≤ n := by exact_mod_cast hm
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  have he : 6*(C*Real.log N) ≤ L := by
    have hh := (div_le_div_iff₀ (by positivity : 0 < N^(θ/2))
      (show 0 < 18*C by positivity)).mp h₂
    linarith only [hh,hl]
  refine ⟨hn,(le_max_left _ _).trans h,(le_max_right _ _).trans h,?_,hl',
    div_pos h₅ hp,(div_le_iff₀ hp).mpr (by linarith),?_,?_,?_⟩
  · have hb := Nat.ceil_lt_add_one (show 0 ≤ 2*(C*Real.log N) by positivity)
    have h₆ : (2:ℝ)*depth N C + 1 ≤ N^(θ/256) := by
      unfold depth
      linarith only [hb,hc',h₃]
    unfold colours
    refine (pow_le_pow_left₀ (by positivity) h₆ 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hn.le,allowance]
    norm_num
    ring_nf
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right he hp.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hp.le
  · have hz := size_pos hl'
    have hh : N^θ ≤ 4*size L := by
      have hk : N^(θ/2) ≤ 2*(2*(L:ℝ)) := by linarith
      have hh := pow_le_pow_left₀ (by positivity) hk 2
      rw [← Real.rpow_mul_natCast hn.le,show θ/2*(↑(2:ℕ):ℝ) = θ by push_cast; ring,
        mul_pow] at hh
      unfold size
      linarith only [hh]
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hz (by positivity)]
    simpa only [one_mul] using hh

theorem allowance_power (hn : 0 < N) : allowance N θ ^ 16 = (N^θ)^(1/8:ℝ) := by
  rw [allowance,← Real.rpow_mul_natCast hn.le,← Real.rpow_mul hn.le]
  congr 1
  norm_num
  ring

end Critical.Tangent.FreeSum
