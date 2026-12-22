import Critical.CollarRanges
import Critical.CollarPhysical
import Critical.RecordRates
import Critical.SeedPlan

/-! A polynomial line length suffices. The polynomial coefficient
is absorbed in one extra power of the record scale. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open Seed
variable {β N n h g δ : ℝ} {a : ℕ}

theorem coupling_bounds (i : Cutoff) (hi : Record.Corridor i.length i)
    (hn : 4*Real.pi^2 ≤ n) (hl : n ≤ i.length) (hu : i.length ≤ 2*n) :
    let g := coupling i.strength i.ε
    0 < g ∧ g ≤ 1 ∧ g⁻¹ ≤ n := by
  intro g
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he : i.y = 2*Real.pi^2 * (g⁻¹)^2 := i.reciprocal
  refine ⟨hg,?_,?_⟩
  · have h : (1:ℝ)^2 ≤ (g⁻¹)^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi^2 by positivity)
      linarith only [hn,hl,hi.lower,he]
    exact (one_le_inv₀ hg).mp (le_of_sq_le_sq h (inv_nonneg.mpr hg.le))
  · have hp : 4 ≤ 2*Real.pi^2 := by nlinarith only [Real.one_le_pi_div_two]
    have hn' : 1 ≤ n := by linarith only [hp,hn]
    apply le_of_sq_le_sq _ (zero_le_one.trans hn')
    nlinarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (g⁻¹)),he,hi.upper,hu,hn']

theorem rate (hn : 1 ≤ n) (hd : 0 < δ)
    (hg : 0 < g ∧ g ≤ 1 ∧ g⁻¹ ≤ n) (hh : 0 < h) (hh' : h ≤ δ/8)
    (hu : h ≤ 1) (ha : h⁻¹ ≤ n^a) : Rate a n δ h g := by
  refine ⟨hn,hg.1,hg.2.1,hg.2.2,hh,hu,ha,?_⟩
  rw [← div_eq_mul_inv,div_le_iff₀ hd]
  linarith only [hh',mul_le_of_le_one_right hh.le hg.2.1]

theorem threshold_le (q : Plan β) (a : ℕ) (ha : ((a+75:ℕ):ℝ) ≤ q.p) :
    ∀ᶠ N in atTop, ∀ {n t : ℝ}, 0 < n → n ≤ 2*N → 0 < t →
      threshold uniformCost q.δ n t a ≤ q.A N t := by
  let C := 2*constant uniformCost q.δ + 2
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop
    (2*|C| *2^(a+74)/q.K)] with N hN h
  have hn := zero_lt_one.trans_le hN
  have he := (div_le_iff₀ q.kernel).mp h
  intro n t hp hn' ht
  have hr : N^(a+75) ≤ N^q.p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN ha
  have hh : 2*C*n^(a+74) ≤ q.K*N^q.p := by
    refine le_trans (b := 2*|C| *(2*N)^(a+74)) (mul_le_mul
      (mul_le_mul_of_nonneg_left (le_abs_self C) (by norm_num))
      (pow_le_pow_left₀ hp.le hn' _) (by positivity) (by positivity)) ?_
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr q.kernel.le)
    rw [show a+75 = (a+74)+1 by omega,pow_succ N (a+74)]
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ N^(a+74))]
  unfold threshold Plan.A
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr ht.le))
  unfold C
  ring

end Critical.Collar
