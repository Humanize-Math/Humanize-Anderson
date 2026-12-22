import PaperAlignment.TwinMomentPartition
import Critical.Dyadic

/-! A variance bound and the small higher cumulants imply a uniform
sixth moment estimate on the centered constant mode. -/
noncomputable section
namespace Critical.Twin
open PAM4D MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 550000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem sixth_cost (A : ℝ) :
    ∀ᶠ k in atTop, ∀ {U : Ω → ℝ}, Integrable U μ → variance U μ ≤ A/scale k →
    let X := fun ω => U ω - ∫ x, U x ∂μ
    (∀ n : ℕ, 3 ≤ n → n ≤ 6 → |realTestedCumulant μ X n| ≤ 1/scale k^3) →
    (∫ ω, |X ω|^6 ∂μ) ≤ (scale k)^(-(5/2):ℝ) := by
  let M := 1 + |A|
  have hm : 1 ≤ M := le_add_of_nonneg_right (abs_nonneg _)
  have ha : A ≤ M^2 := (le_abs_self A).trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ hm (by decide)))
  let D := ((slotPartitions 6).card:ℝ) * M^6
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (max 1 (D^2)))] with k hk
  intro U hi hv X h
  have hn := scale_pos k
  have hs : 1 ≤ Real.sqrt (scale k) := Real.one_le_sqrt.mpr (le_trans (le_max_left _ _) hk)
  have he : (Real.sqrt (scale k))^6 = (scale k)^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt hn.le]
  have hb : ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
      |realTestedCumulant μ X n| ≤ (M/Real.sqrt (scale k))^n := by
    intro n hl hu
    obtain ⟨h₁,h₂⟩ := first_two hi
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl|rfl|hl'
    · unfold X
      rw [h₁,abs_zero]
      unfold M
      positivity
    · unfold X
      rw [h₂,abs_of_nonneg (variance_nonneg U μ),div_pow,Real.sq_sqrt hn.le]
      exact hv.trans (div_le_div_of_nonneg_right ha hn.le)
    refine (h n hl' hu).trans ?_
    rw [div_pow,← he]
    exact div_le_div₀ (zero_le_one.trans (one_le_pow₀ hm)) (one_le_pow₀ hm) (by positivity) (pow_le_pow_right₀ hs hu)
  refine (bound_six hb).trans ?_
  rw [div_pow,he,←mul_div_assoc]
  have hd : D ≤ Real.sqrt (scale k) := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hk)
  refine (div_le_div_of_nonneg_right hd (pow_nonneg hn.le 3)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_sub hn]
  congr 1
  norm_num

end Critical.Twin
end
