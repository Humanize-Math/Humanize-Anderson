import FixedMass.SharpSobolev

/-! Lower semicontinuity of the fourth moment, with finiteness proved
before the limiting Bochner integral is used. -/

open Filter MeasureTheory PAM4D
open scoped ENNReal Topology

namespace FixedMass

theorem talenti_memLp_four_iff {u : Coordinates 4 → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    MemLp u 4 volume ↔ Integrable (fun x ↦ u x ^ 4) := by
  have h := integrable_norm_rpow_iff (p := 4) hu (by norm_num) (by norm_num)
  norm_num only [ENNReal.toReal_ofNat] at h
  rw [← h]
  have he (x : Coordinates 4) : ‖u x‖ ^ (4 : ℝ) = u x ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  simp_rw [he]

theorem talenti_fourth_fatou {S : ℝ} (hS : 0 < S)
    (u : Coordinates 4 → ℝ) (v : ℕ → Coordinates 4 → ℝ)
    (hu : AEStronglyMeasurable u volume) (hv : ∀ n, MemLp (v n) 4 volume)
    (hlim : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n ↦ v n x) atTop (𝓝 (u x)))
    (b : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E) (hb : Tendsto b atTop (𝓝 E))
    (hbound : ∀ n, S * Real.sqrt (∫ x, v n x ^ 4) ≤ b n) :
    MemLp u 4 volume ∧ S * Real.sqrt (∫ x, u x ^ 4) ≤ E := by
  let F (n : ℕ) (x : Coordinates 4) := ENNReal.ofReal (v n x ^ 4)
  have hI (n : ℕ) : Integrable (fun x ↦ v n x ^ 4) :=
    (talenti_memLp_four_iff (hv n).aestronglyMeasurable).mp (hv n)
  have hpos (t : ℝ) : 0 ≤ t ^ 4 := by positivity
  have hupper (n : ℕ) : (∫⁻ x, F n x) ≤ ENNReal.ofReal ((b n / S)^2) := by
    have hR : Real.sqrt (∫ x, v n x ^ 4) ≤ b n / S :=
      (le_div_iff₀' hS).mpr (hbound n)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
    rw [Real.sq_sqrt (integral_nonneg (fun x ↦ hpos (v n x)))] at hsq
    exact (ofReal_integral_eq_lintegral_ofReal (hI n)
      (.of_forall fun x ↦ hpos (v n x))).symm.trans_le (ENNReal.ofReal_le_ofReal hsq)
  have hL : (∫⁻ x, ENNReal.ofReal (u x ^ 4)) ≤ ENNReal.ofReal ((E / S)^2) := by
    calc
      _ = ∫⁻ x, liminf (fun n ↦ F n x) atTop := by
        apply lintegral_congr_ae
        filter_upwards [hlim] with x hx
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 4)).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, F n x) atTop :=
        lintegral_liminf_le' (fun n ↦ (hI n).aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun n ↦ ENNReal.ofReal ((b n / S)^2)) atTop :=
        liminf_le_liminf (.of_forall hupper)
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hb.div_const S).pow 2)).liminf_eq
  have hU : Integrable (fun x ↦ u x ^ 4) := by
    refine ⟨hu.pow 4, ?_⟩
    change (∫⁻ x, ‖u x ^ 4‖ₑ) < ⊤
    simp_rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (hpos _)]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(talenti_memLp_four_iff hu).mpr hU, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hU (.of_forall fun x ↦ hpos (u x))] at hL
  have h := Real.sqrt_le_sqrt (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _ ) |>.mp hL)
  rw [Real.sqrt_sq (div_nonneg hE hS.le)] at h
  exact (le_div_iff₀' hS).mp h

end FixedMass
