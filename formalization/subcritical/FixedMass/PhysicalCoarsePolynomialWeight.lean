import FixedMass.PhysicalCoarseDiagonalHeatLimit
import PAM4D.Localization

/-! Polynomial envelope in physical coordinates for the outer heat
tests of the growing-period coarse pairing. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def coarsePolynomialWeight {L : ℝ} (r : ℝ) (x : PAMTorus L) : ℝ :=
  ((1+(‖x‖/r)^2)^6)⁻¹

theorem coarsePolynomialWeight_nonneg {L r : ℝ} (x : PAMTorus L) :
    0 ≤ coarsePolynomialWeight r x := by unfold coarsePolynomialWeight; positivity

theorem coarsePolynomialWeight_le_one {L r : ℝ} (x : PAMTorus L) :
    coarsePolynomialWeight r x ≤ 1 := by
  unfold coarsePolynomialWeight
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)) :
    1 ≤ (1+(‖x‖/r)^2)^6)

theorem continuous_coarsePolynomialWeight {L : ℝ} (r : ℝ) :
    Continuous (coarsePolynomialWeight (L := L) r) := by
  unfold coarsePolynomialWeight
  exact ((continuous_const.add ((continuous_norm.div_const r).pow 2)).pow 6).inv₀ (by intro; positivity)

theorem coarsePolynomialWeight_le_mul_of_dist_le {L r : ℝ}
    (hr : 0 < r) {x y : PAMTorus L} (h : dist x y ≤ r) :
    coarsePolynomialWeight r x ≤ (3:ℝ)^6 * coarsePolynomialWeight r y := by
  have hN : ‖y‖ ≤ ‖x‖ + r := by
    have h' := norm_add_le (y-x) x
    rw [sub_add_cancel,← dist_eq_norm,dist_comm] at h'
    linarith only [h,h']
  have hD : ‖y‖/r ≤ ‖x‖/r+1 := by
    rw [← div_self hr.ne',← add_div]
    exact div_le_div_of_nonneg_right hN hr.le
  have hBase : 1+(‖y‖/r)^2 ≤ 3*(1+(‖x‖/r)^2) := by
    have h' := pow_le_pow_left₀ (div_nonneg (norm_nonneg y) hr.le) hD 2
    nlinarith only [h',sq_nonneg (‖x‖/r-1)]
  have hPow := pow_le_pow_left₀ (show 0 ≤ 1+(‖y‖/r)^2 by positivity) hBase 6
  unfold coarsePolynomialWeight
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_pow] using hPow)

set_option maxHeartbeats 850000 in
theorem exists_integral_coarsePolynomialWeight_unit_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r →
      (∫ x : UnitTorus, coarsePolynomialWeight r x) ≤ B*r^4 := by
  let W (u : Coordinates 4) := ((1+‖u‖^2)^6)⁻¹
  have hWI : Integrable W := by
    have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (Coordinates 4)))
      (r := 12) (by norm_num [Coordinates,Module.finrank_pi])
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only [W]
    rw [show -(12 : ℝ)/2 = -((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity),Real.rpow_natCast]
  let B := ∫ u, W u
  have hB : 0 ≤ B := integral_nonneg (fun _ ↦ by dsimp only [W]; positivity)
  refine ⟨B,hB,?_⟩
  intro r _ hr
  have hD := torusUVDilation_haarIntegral (L := 1) hr
    (continuous_coarsePolynomialWeight (L := 1) r).stronglyMeasurable
  have hNorm (p : PAMTorus (1/r)) : ‖torusUVDilation 1 r p‖ = r*‖p‖ := by
    have h := torusUVDilation_dist (L := 1) hr p 0
    rw [torusUVDilation_zero,dist_zero_right,dist_zero_right] at h
    exact h
  have hD' (p : PAMTorus (1/r)) : coarsePolynomialWeight r (torusUVDilation 1 r p) = coarsePolynomialWeight 1 p := by
    unfold coarsePolynomialWeight
    rw [hNorm,div_one,mul_div_cancel_left₀ _ hr.ne']
  rw [hD]
  simp_rw [hD']
  have hMap := integral_map (measurePreserving_torusProjection4_centered (1/r)).aemeasurable
    (continuous_coarsePolynomialWeight (L := 1/r) 1).aestronglyMeasurable
  rw [(measurePreserving_torusProjection4_centered (1/r)).map_eq] at hMap
  have hInt : (∫ p : PAMTorus (1/r), coarsePolynomialWeight 1 p) ≤ B := by
    rw [hMap]
    have hEq : (fun a ↦ coarsePolynomialWeight 1 (torusProjection4 (1/r) a)) =ᵐ[
        (volume : Measure (Coordinates 4)).restrict (centeredCoarsePeriodCell (1/r))] W := by
      filter_upwards [ae_restrict_mem (measurableSet_centeredCoarsePeriodCell (1/r))] with a ha
      unfold coarsePolynomialWeight W
      rw [coarseProjection_norm_eq (1/r) a ha,div_one]
    rw [integral_congr_ae hEq]
    exact setIntegral_le_integral hWI (ae_of_all _ fun _ ↦ by dsimp only [W]; positivity)
  exact (mul_le_mul_of_nonneg_left hInt (pow_nonneg hr.le _)).trans_eq (mul_comm _ _)

end FixedMass
