import PaperAlignment.WaveEntryGrowth
import PaperAlignment.WavePriceLoss

/-! Uniform costs after the growing sum and the determinant. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 250000


namespace Growth

open Single
variable {j k : ℕ} {x : ℝ}

theorem scale_bound (j : ℕ) : ∀ᶠ k in atTop, scale k ≤ size j k := by
  have hb : 0 < b j := by unfold b; positivity
  filter_upwards [scale_tendsto.eventually
    (Real.isLittleO_log_id_atTop.bound hb)] with k h
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn),
    abs_of_pos (scale_pos k)] at h
  exact (Real.log_le_iff_le_exp (scale_pos k)).mp h

theorem variance_bound (j : ℕ) :
    ∀ᶠ k in atTop, varPrice j k ≤ (size j k)^43 := by
  filter_upwards [normalized j,low_box j,scale_bound j,
    (grows j).eventually (eventually_ge_atTop 2)] with k hh hb hs hx
  let x := size j k
  have hx₀ : 0 ≤ x := by change 0 ≤ size j k; linarith
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hn₀ := scale_pos k
  have he : ((2^k:ℕ):ℝ) = scale k := by simp [scale]
  have hw : (∑ p : WaveIndex (2^k), offPrice j k (momentum p)) ≤ (scale k)^4*x^38 := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun p _ => (hh _ (hb p)).2)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp [WaveIndex,Fintype.card_fun,scale,x]
  unfold varPrice
  rw [he]
  have hg := (div_le_div_of_nonneg_right hw (sq_nonneg (scale k))).trans
    (div_le_self (by positivity) (one_le_pow₀ hn))
  have hl := hg.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (scale_pos k).le hs 4) (by positivity))
  exact ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right hx (by positivity))).trans_eq (by ring)

theorem density_bound (j : ℕ) :
    ∀ᶠ k in atTop, densityPrice j k ≤ (size j k)^160 := by
  have hf : ∀ᶠ k in atTop, ∀ p ∈ directions, Small j k p :=
    (Filter.eventually_all_finset directions).mpr (fun p _ => low_fixed j p)
  filter_upwards [normalized j,hf,low_fixed j 0,
    (grows j).eventually (eventually_ge_atTop 96),
    (grows j).eventually (eventually_ge_atTop (1+directions.card:ℝ))] with k hh hb hz hx hc
  let x := size j k
  have hx₀ : 2 ≤ x := by change 2 ≤ size j k; linarith
  have hx₁ : 1 ≤ x := by linarith
  have hd : differencePrice j k ≤ x^39 := by
    unfold differencePrice
    refine (add_le_add (hh _ hz).1 (Finset.sum_le_sum
      (fun p hp => (hh p (hb p hp)).1))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← one_add_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)
  have hn : 0 ≤ differencePrice j k := by
    have hu (p) : 0 ≤ diagPrice j k p := (abs_nonneg _).trans ((diag_priced j k p).bound 0)
    exact add_nonneg (hu _) (Finset.sum_nonneg fun p _ => hu p)
  have he : 1+differencePrice j k ≤ x^40 := by
    refine (add_le_add (one_le_pow₀ (n := 39) hx₁) hd).trans ?_
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right hx₀ (by positivity)).trans_eq (by ring)
  exact (mul_le_mul (mul_le_mul hx (pow_le_pow_left₀ (by positivity) he 3)
    (by positivity) (by positivity)) hd hn (by positivity)).trans_eq (by ring)

end Growth
end Critical.Waves
