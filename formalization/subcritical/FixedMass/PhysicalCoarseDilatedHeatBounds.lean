import FixedMass.PhysicalCoarsePeriodicHeatTestBounds
import FixedMass.PhysicalCoarsePolynomialWeight

/-! Uniform component bounds for each physical test obtained by
periodizing Euclidean data, applying the remaining heat time and
dilating to the unit torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem exists_coarseGaussian_le_polynomial {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, Real.exp (-(x^2/(16*T))) ≤ B * ((1+x^2)^6)⁻¹ := by
  let d := max 1 (16*T)
  let B := d^6*(2:ℝ)^6*720
  have hd : 0 ≤ d := zero_le_one.trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,fun x ↦ ?_⟩
  let a := x^2/(16*T)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hD : 1+x^2 ≤ d*(1+a) := by
    rw [mul_add,mul_one]
    have hxa : x^2 = (16*T)*a := by dsimp only [a]; field_simp
    exact add_le_add (le_max_left _ _) (hxa ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  have hExp : (1+a)^6 ≤ (2:ℝ)^6*720*Real.exp a := by
    by_cases h : a ≤ 1
    · have h₁ : 1 ≤ Real.exp a := Real.one_le_exp_iff.mpr ha
      calc
        _ ≤ (2:ℝ)^6 := pow_le_pow_left₀ (by positivity) (by linarith only [h]) 6
        _ ≤ (2:ℝ)^6 * (720 * Real.exp a) := le_mul_of_one_le_right (by positivity) (by linarith only [h₁])
        _ = _ := by ring
    · have h₁ : a^6 ≤ 720 * Real.exp a := by
        have hI := Real.pow_div_factorial_le_exp a ha 6
        have hI' : a^6/720 ≤ Real.exp a := by simpa [Nat.factorial] using hI
        simpa only [mul_comm (Real.exp a) 720] using
          (div_le_iff₀ (by norm_num : 0 < (720 : ℝ))).mp hI'
      calc
        _ ≤ (2*a)^6 := pow_le_pow_left₀ (by positivity) (by linarith only [lt_of_not_ge h]) 6
        _ = (2:ℝ)^6 * a^6 := mul_pow _ _ _
        _ ≤ (2:ℝ)^6 * (720 * Real.exp a) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = _ := by ring
  have hPow : (1+x^2)^6 ≤ d^6*((2:ℝ)^6*720*Real.exp a) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+x^2 by positivity) hD 6
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hExp (pow_nonneg hd _))
  change Real.exp (-a) ≤ B * ((1+x^2)^6)⁻¹
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),Real.exp_neg,← div_eq_inv_mul]
  exact (div_le_iff₀ (Real.exp_pos _)).2 (hPow.trans_eq (by dsimp only [B]; ring))

def unitCoarseDilatedHeatProfile {r : ℝ} [Fact (0 < (1 : ℝ)/r)]
    {t : ℝ} (ht : 0 < t) (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f) : C(UnitTorus, ℝ) :=
  unitCoarseDilatedTest (r := r) (coarsePeriodicHeatProfileContinuous (L := 1/r) ht f hf hfi)

theorem norm_torusUVDilation_unit {r : ℝ} [Fact (0 < (1 : ℝ)/r)]
    (hr : 0 < r) (y : PAMTorus (1/r)) : ‖torusUVDilation 1 r y‖ = r*‖y‖ := by
  simpa only [torusUVDilation_zero,dist_zero_right] using torusUVDilation_dist (L := 1) hr y 0

set_option maxHeartbeats 1300000 in
theorem exists_unitCoarseDilatedHeatProfile_bounds {τ T R : ℝ}
    (hτ : 0 < τ) (hT : 0 < T) (hR : 0 ≤ R)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (hSupp : ∀ y, R < ‖y‖ → f y = 0) {K : ℝ≥0} (hK : LipschitzWith K f) :
    ∃ (B : ℝ) (C : ℝ≥0), 0 ≤ B ∧
      ∀ {r t : ℝ} [Fact (0 < (1 : ℝ)/r)] (hr : 0 < r), 2*Real.sqrt T ≤ 1/r →
      ∀ ht : t ∈ Icc τ T,
        let p := unitCoarseDilatedHeatProfile (r := r) (hτ.trans_le ht.1) f hf hfi
        (∀ x, ‖p x‖ ≤ B * coarsePolynomialWeight r x) ∧ ‖p‖ ≤ B ∧
          (∫ x, ‖p x‖) ≤ r^4*∫ y, ‖f y‖ ∧
          LipschitzWith ⟨(C : ℝ)/r,div_nonneg C.coe_nonneg hr.le⟩ p := by
  obtain ⟨A,hA,hGauss⟩ := exists_coarsePeriodicHeatProfile_gaussian_bound_on_window hτ hT hR
  obtain ⟨G,hG,hExp⟩ := exists_coarseGaussian_le_polynomial hT
  obtain ⟨C,hLip⟩ := exists_coarsePeriodicHeatProfile_lipschitz_on_window hτ hT hR f hf hfi hSupp hK
  obtain ⟨D,_hD,hLone⟩ := exists_coarsePeriodicHeatProfile_sup_l1_on_window hτ hT
  let B := A*(∫ y, ‖f y‖)*G
  have hL₁ : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hA hL₁) hG
  refine ⟨B,C,hB,?_⟩
  intro r t _ hr hL ht p
  have hW (x : UnitTorus) : ‖p x‖ ≤ B * coarsePolynomialWeight r x := by
    let e := torusUVDilation 1 r
    let y := e.symm x
    have hy : e y = x := e.apply_symm_apply x
    have hX : ‖x‖/r = ‖y‖ := by
      rw [← hy,norm_torusUVDilation_unit hr,mul_div_cancel_left₀ _ hr.ne']
    obtain ⟨u,hu,huC⟩ := exists_coarseCenteredLift_mem (1/r) y
    change ‖coarsePeriodicHeatProfile (1/r) t f y‖ ≤ _
    rw [← hu,Real.norm_eq_abs]
    have hUy : ‖u‖ = ‖y‖ := by rw [← hu,coarseProjection_norm_eq (1/r) u huC]
    exact (hGauss hL ht f hf hfi hSupp u huC).trans ((mul_le_mul_of_nonneg_left (hExp ‖u‖)
      (mul_nonneg hA hL₁)).trans_eq (by rw [coarsePolynomialWeight,hX,← hUy]; dsimp only [B]; ring))
  have hP : ‖p‖ ≤ B := (ContinuousMap.norm_le _ hB).2 fun x ↦
    (hW x).trans (mul_le_of_le_one_right hB (coarsePolynomialWeight_le_one x))
  have hInt : (∫ x, ‖p x‖) ≤ r^4 * ∫ y, ‖f y‖ := by
    dsimp only [p,unitCoarseDilatedHeatProfile]
    rw [integral_norm_unitCoarseDilatedTest hr]
    exact mul_le_mul_of_nonneg_left (hLone hL ht f hf hfi).2 (pow_nonneg hr.le _)
  refine ⟨hW,hP,hInt,?_⟩
  exact lipschitz_unitCoarseDilatedTest hr _ (hLip hL ht)

end FixedMass
