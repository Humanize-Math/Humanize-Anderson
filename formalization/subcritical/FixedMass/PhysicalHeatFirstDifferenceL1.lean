import FixedMass.PhysicalHeatFirstDifference
import FixedMass.PhysicalCoarsePolynomialWeight
import FixedMass.PhysicalCoarseDilatedHeatBounds
import FixedMass.TorusSpatialReflection

/-! The Euclidean-scale first difference yields the total variation bound
for the actual heat probes on the unit torus. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_integral_abs_unitTorusHeat_firstDifference_le {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} [Fact (0 < (1:ℝ)/r)] (hr : 0 < r),
      2*Real.sqrt (4*σ) ≤ 1/r → ∀ x y : UnitTorus, dist x y ≤ r →
      (∫ z : UnitTorus, |compactTorusHeat4 1 (σ*r^2) (y-z)-compactTorusHeat4 1 (σ*r^2) (x-z)|) ≤
        C*(dist x y/r) := by
  obtain ⟨A,hA,hHeat⟩ := exists_weighted_coarsePeriodic_heat_firstDifference_le hσ hσ 12
  obtain ⟨B,hB,hWeight⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨A*B,by positivity,?_⟩
  intro r _ hr hL x y hxy
  let e := torusUVDilation 1 r
  let f (z : UnitTorus) := |compactTorusHeat4 1 (σ*r^2) (y-z)-compactTorusHeat4 1 (σ*r^2) (x-z)|
  let w (z : UnitTorus) := coarsePolynomialWeight r (x-z)
  let d := dist x y/r
  have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have hPoint (z : UnitTorus) : f z ≤ (r⁻¹^4*(A*d))*w z := by
    let a := e.symm (x-z)
    let b := e.symm (y-z)
    have ha : e a = x-z := e.apply_symm_apply _
    have hb : e b = y-z := e.apply_symm_apply _
    have hD : dist a b = d := by
      apply (eq_div_iff hr.ne').2
      rw [mul_comm,← torusUVDilation_dist (L := 1) hr a b,ha,hb,dist_sub_right]
    have hD₁ : dist a b ≤ 1 := by rw [hD]; exact (div_le_one hr).2 hxy
    have hH := hHeat hL (show σ ∈ Icc σ σ from ⟨le_rfl,le_rfl⟩) a b hD₁
    rw [hD] at hH
    have hAn : ‖x-z‖/r = ‖a‖ := by rw [← ha,norm_torusUVDilation_unit hr,mul_div_cancel_left₀ _ hr.ne']
    let D := (1+‖a‖^2)^6
    have hD₀ : 0 < D := by dsimp only [D]; positivity
    have hQ : D ≤ (1+‖a‖)^12 := by
      rw [show (12:ℕ) = 2*6 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith only [norm_nonneg a]) _
    have hW : w z = D⁻¹ := by dsimp only [w,D,coarsePolynomialWeight]; rw [hAn]
    let G := |compactTorusHeat4 (1/r) σ b-compactTorusHeat4 (1/r) σ a|
    have hG : G ≤ (A*d)*w z := by
      rw [hW,← div_eq_mul_inv,le_div_iff₀ hD₀,mul_comm G D]
      exact (mul_le_mul_of_nonneg_right hQ (abs_nonneg _)).trans hH
    have hF : f z = r⁻¹^4*G := by
      dsimp only [f,G]
      rw [← ha,← hb,show σ*r^2 = r^2*σ by ring,torusUVDilation_heat hr,torusUVDilation_heat hr,← mul_sub,abs_mul,
        abs_of_nonneg (by positivity)]
    rw [hF,mul_assoc]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  have hFc : Continuous f :=
    (((uvCompactTorusHeat4_continuous (mul_pos hσ (sq_pos_of_pos hr))).comp (continuous_const.sub continuous_id)).sub
      ((uvCompactTorusHeat4_continuous (mul_pos hσ (sq_pos_of_pos hr))).comp (continuous_const.sub continuous_id))).abs
  have hWc : Continuous w := (continuous_coarsePolynomialWeight r).comp (continuous_const.sub continuous_id)
  haveI : (volume : Measure UnitTorus).IsNegInvariant := ⟨measurePreserving_unitTorus_neg.map_eq⟩
  calc
    _ ≤ ∫ z : UnitTorus, (r⁻¹^4*(A*d))*w z :=
      integral_mono (hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul hWc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hPoint
    _ = (r⁻¹^4*(A*d))*(∫ z : UnitTorus, coarsePolynomialWeight r z) := by
      rw [integral_const_mul]
      exact congrArg _ (integral_sub_left_eq_self (coarsePolynomialWeight r) volume x)
    _ ≤ (r⁻¹^4*(A*d))*(B*r^4) :=
      mul_le_mul_of_nonneg_left (hWeight hr) (by positivity)
    _ = _ := by
      rw [show (r⁻¹^4*(A*d))*(B*r^4) = (r⁻¹^4*r^4)*(A*B*d) by ring,← mul_pow,inv_mul_cancel₀ hr.ne',
        one_pow,one_mul]

end FixedMass
