import FixedMass.PhysicalPointMeanWeight
import FixedMass.NonlinearLocalizedPointLimits

/-! A logarithmic loss in the ordinary mean is harmless at the rough
threshold, uniformly over the actual near pairs. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem eventually_physicalPointMean_log_le_threshold
    {I : Type*} {l : Filter I} {strength B C : ℝ} (hstrength : 0 < strength)
    (hB : 0 ≤ B) (hC : 0 ≤ C) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (L z : I → ℝ) (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (hScale : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i) (p : ℕ) :
    ∀ᶠ i in l, ∀ {d : ℝ}, 0 ≤ d → d ≤ B*(1+|Real.log (z i)|) →
      (1+d)^16*(C*(1+Real.log (L i))^p/L i) ≤ z i/4 := by
  let d₀ (i : I) := B*(1+|Real.log (z i)|)
  let E (i : I) := (1+Real.log (L i))^p/Real.sqrt (L i)
  have hD (i : I) : 0 ≤ d₀ i := by dsimp only [d₀]; positivity
  have hLim := (tendsto_weighted_smallThreshold_nonlinear_remainder L z d₀ hL hz hB hstrength hk₀ hScale
    (Eventually.of_forall (fun i ↦ ⟨hD i,le_rfl⟩)) p 0).const_mul (C/strength)
  rw [mul_zero] at hLim
  filter_upwards [hLim.eventually (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),hScale,
    hL.eventually_ge_atTop (1:ℝ),hz self_mem_nhdsWithin] with i hiLim hiScale hiL hiz
  intro d hd hD'
  have hzi : 0 < z i := hiz
  have hL₀ : 0 < L i := zero_lt_one.trans_le hiL
  have hS : 0 < Real.sqrt (L i) := Real.sqrt_pos.mpr hL₀
  have hPow : 1 ≤ (1+Real.log (L i))^k₀ := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hiL))
  have hLower : strength/Real.sqrt (L i) ≤ z i := by
    unfold roughThreshold at hiScale
    rw [show -(1:ℝ)/2 = -(1/2:ℝ) by ring,Real.rpow_neg hL₀.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv] at hiScale
    exact (le_mul_of_one_le_right (by positivity) hPow).trans hiScale
  have hW : (1+d)^16 ≤ (1+d₀ i)^16 :=
    pow_le_pow_left₀ (add_nonneg zero_le_one hd) (add_le_add_left hD' 1) 16
  have hP : 0 ≤ (1+Real.log (L i))^p := pow_nonneg (by linarith only [Real.log_nonneg hiL]) _
  have hNorm : C*(1+Real.log (L i))^p/L i ≤ z i*((C/strength)*E i) := by
    have h := mul_le_mul_of_nonneg_right hLower
      (show 0 ≤ (C/strength)*E i from mul_nonneg (div_nonneg hC hstrength.le) (div_nonneg hP hS.le))
    have hEq : (strength/Real.sqrt (L i))*(C/strength*E i) = C*(1+Real.log (L i))^p/L i := by
      dsimp only [E]
      generalize (1+Real.log (L i))^p = H
      field_simp [hS.ne',hstrength.ne']
      calc
        _ = strength*(C*H)*(Real.sqrt (L i)*Real.sqrt (L i)) := by
          rw [← pow_two,Real.sq_sqrt hL₀.le]
        _ = _ := by ring
    rw [hEq] at h
    exact h
  have hLim' : (C/strength)*((1+d₀ i)^16*E i) ≤ 1/4 := by
    have h₀ : E i ≤ E i+z i*(1+|Real.log (z i)|)^0 := le_add_of_nonneg_right (by positivity)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ (by dsimp only [d₀]; positivity))
      (div_nonneg hC hstrength.le)).trans hiLim.le
  calc
    _ ≤ (1+d)^16*(z i*((C/strength)*E i)) := mul_le_mul_of_nonneg_left hNorm (by positivity)
    _ ≤ (1+d₀ i)^16*(z i*((C/strength)*E i)) :=
      mul_le_mul_of_nonneg_right hW (mul_nonneg hzi.le (mul_nonneg (div_nonneg hC hstrength.le)
        (div_nonneg hP hS.le)))
    _ = z i*((C/strength)*((1+d₀ i)^16*E i)) := by
      generalize (1+d₀ i)^16 = A
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hLim' hzi.le).trans_eq (by ring)

end FixedMass
