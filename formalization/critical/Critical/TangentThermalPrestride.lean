import Critical.PivotRegime

noncomputable section
namespace Critical.Tangent.Radii.Fit
open Filter Topology
set_option maxHeartbeats 560000

variable {N A θ C : ℝ} {i j r : ℕ} (p : Fit N A θ)
local notation "rad" => radius N A θ
local notation "last" => count N A θ
include p

theorem stride (hN : 4 ≤ N) (hr : 2 ≤ θ*r)
    (hi : i+r ≤ j) (hj : j ≤ last) : A^2 * rad i^2 ≤ rad j^2 := by
  have hn := zero_lt_one.trans p.positive
  have hii : i ≤ last := by omega
  have hw : (r:ℝ) ≤ (j:ℝ) - i := le_sub_iff_add_le.mpr
    (by rw [add_comm];exact_mod_cast hi)
  have he : 2*Real.log N ≤ phase N A θ j - phase N A θ i := by
    refine (mul_le_mul_of_nonneg_right hr (Real.log_nonneg p.positive.le)).trans ?_
    have hl := mul_le_mul hw p.step_lo
      (mul_nonneg p.power.le (Real.log_nonneg p.positive.le)) ((Nat.cast_nonneg _).trans hw)
    unfold phase
    linarith only [hl]
  have hu : 2*A ≤ Real.exp (phase N A θ j - phase N A θ i) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr he)
    rw [two_mul (Real.log N),Real.exp_add,Real.exp_log hn]
    linarith only [p.high,mul_le_mul_of_nonneg_right hN hn.le]
  have hd : A*rad i ≤ rad j := by
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hu
    refine (mul_le_mul_of_nonneg_left (p.brackets hii).2 (hn.le.trans p.low)).trans
      (le_trans ?_ (p.brackets hj).1)
    linarith only [hu]
  rw [←mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (hn.le.trans p.low) (p.pos hii).le) hd _

theorem site_ratio (h : Regime C N θ)
    (hi : i ≤ j) (hj : j ≤ last) :
    rad j^2 ≤ A^(4*(j-i)) * rad i^2 := by
  have ha := p.positive.trans_le p.low
  induction hi with
  | refl => simp
  | @step k hk ih =>
    have hk' : k ≤ last := Nat.le_of_succ_le hj
    have hu := (div_le_iff₀ (p.pos hk')).mp (h.bounds p hj).2.2
    have hr := hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (Real.rpow_nonneg (zero_lt_one.trans p.positive).le _)
      ((Real.rpow_le_self_of_one_le p.positive.le p.power_le).trans p.low) 2)
      (p.pos hk').le)
    calc
      rad (k+1)^2 ≤ (A^2*rad k)^2 := pow_le_pow_left₀ (p.pos hj).le hr 2
      _ = A^4 * rad k^2 := by ring
      _ ≤ A^4 * (A^(4*(k-i))*rad i^2) := mul_le_mul_of_nonneg_left (ih hk') (by positivity)
      _ = A^(4*(k.succ-i))*rad i^2 := by rw [Nat.succ_sub hk,Nat.mul_succ,pow_add];ring

theorem site_le (h : Regime C N θ)
    (hi : i ≤ j) (hj : j ≤ last) : rad i ≤ rad j := by
  induction hi with
  | refl => exact le_rfl
  | @step k hk ih =>
    have hk' : k ≤ last := Nat.le_of_succ_le hj
    refine (ih hk').trans ?_
    exact ((one_le_div (p.pos hk')).mp ((by norm_num : (1:ℝ) ≤ 16).trans
      (h.bounds p hj).1))

end Critical.Tangent.Radii.Fit
