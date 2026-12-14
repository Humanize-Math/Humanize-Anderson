import PAM4D.PhysicalDiagram

/-!
# A density bound for the tail of the periodic heat kernel

Every lift of a point in the intrinsic tail has Euclidean length at
least the intrinsic radius. The Euclidean tail estimate therefore
passes to every image in the heat kernel sum.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace PAM4D

private theorem euclideanHeat4_tail_density {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    {x : Coordinates 4} (hx : a ≤ Real.sqrt (squareSum x)) :
    euclideanHeat4 t x ≤ 4 * Real.exp (-(a ^ 2) / (8 * t)) * euclideanHeat4 (2 * t) x := by
  have hs := (pow_le_pow_left₀ ha hx 2).trans_eq (Real.sq_sqrt (squareSum_nonneg x))
  have hCoeff : ((4 * Real.pi * t) ^ 2)⁻¹ = 4 * ((4 * Real.pi * (2 * t)) ^ 2)⁻¹ := by
    field_simp [ht.ne', Real.pi_ne_zero]
    ring
  have hExpo : Real.exp (-squareSum x / (4 * t)) ≤
      Real.exp (-(a ^ 2) / (8 * t)) * Real.exp (-squareSum x / (4 * (2 * t))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := div_le_div_of_nonneg_right hs (show 0 ≤ 8 * t by positivity)
    linarith only [h, show -squareSum x / (4 * t) = -2 * (squareSum x / (8 * t)) by ring,
      show -(a ^ 2) / (8 * t) + -squareSum x / (4 * (2 * t)) =
        -(a ^ 2 / (8 * t)) - squareSum x / (8 * t) by ring]
  simp only [euclideanHeat4]
  rw [hCoeff]
  exact (mul_le_mul_of_nonneg_left hExpo (by positivity)).trans_eq (by ring)

/-- In the intrinsic torus tail, the original density is bounded by the
heat kernel at double time, with an explicit Gaussian penalty. -/
theorem compactTorusHeat4_tail_density {L t a : ℝ} [hL : Fact (0 < L)] (ht : 0 < t) (ha : 0 ≤ a)
    {x : PAMTorus L} (hx : a ≤ dist x 0) :
    compactTorusHeat4 L t x ≤ 4 * Real.exp (-(a ^ 2) / (8 * t)) * compactTorusHeat4 L (2 * t) x := by
  let z := torusRepresentative4 L x
  let C := 4 * Real.exp (-(a ^ 2) / (8 * t))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLift (k : Grid 4) : a ≤ Real.sqrt (squareSum (z + gridPoint L k)) := by
    have h := torusProjection4_dist_le_lift L (z + gridPoint L k)
    rw [torusProjection4_add_grid, show torusProjection4 L z = x from torusProjection4_representative L x] at h
    exact hx.trans h
  have h : periodHeat4 L t z ≤ ENNReal.ofReal C * periodHeat4 L (2 * t) z := by
    unfold periodHeat4 periodize
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (euclideanHeat4_tail_density ht ha (hLift k))
  have hFinite : ENNReal.ofReal C * periodHeat4 L (2 * t) z ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (periodHeat4_finite hL.out (by positivity) z)).ne
  have hReal := ENNReal.toReal_mono hFinite h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hReal
  exact hReal

end PAM4D
