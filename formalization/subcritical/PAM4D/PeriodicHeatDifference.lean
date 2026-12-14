import PAM4D.GaussianSecondDifference
import PAM4D.Torus
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Centered second differences of the periodic product heat kernel

Periodization is taken in every exterior coordinate. A common shift of
the center can then be integrated against the anchor heat density.
-/

open Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

variable {n : ℕ}

private theorem ennreal_tsum_prod_fin {I : Type*} (F : Fin n → I → ℝ≥0∞) :
    (∑' k : Fin n → I, ∏ j, F j (k j)) = ∏ j, ∑' i : I, F j i := by
  induction n with
  | zero =>
    letI : Unique (Fin 0 → I) := ⟨⟨fun i ↦ Fin.elim0 i⟩, fun k ↦ funext fun i ↦ Fin.elim0 i⟩
    rw [tsum_fintype]
    simp
  | succ n ih =>
    let e : I × (Fin n → I) ≃ (Fin (n + 1) → I) := {
      toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun v ↦ (v 0, fun j ↦ v j.succ)
      left_inv := by intro p; simp
      right_inv := by
        intro v
        funext j
        refine Fin.cases ?_ (fun _ ↦ ?_) j <;> simp }
    rw [← e.tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left]
    rw [ih, ENNReal.tsum_mul_right]

private theorem prod_periodHeat4Real {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (x : Fin n → Coordinates 4) :
    Summable (fun k : Fin n → Grid 4 ↦ ∏ j, euclideanHeat4 t (x j + gridPoint L (k j))) ∧
      (∑' k : Fin n → Grid 4, ∏ j, euclideanHeat4 t (x j + gridPoint L (k j))) =
        ∏ j, periodHeat4Real L t (x j) := by
  let F (j : Fin n) (k : Grid 4) := ENNReal.ofReal (euclideanHeat4 t (x j + gridPoint L k))
  have hSum : (∑' k : Fin n → Grid 4, ∏ j, F j (k j)) =
      ∏ j, periodHeat4 L t (x j) := ennreal_tsum_prod_fin F
  have hFinite : (∑' k : Fin n → Grid 4, ∏ j, F j (k j)) ≠ ∞ := by
    rw [hSum]
    exact (ENNReal.prod_lt_top fun j _ ↦ periodHeat4_finite hL ht (x j)).ne
  have hReal (k : Fin n → Grid 4) : (∏ j, F j (k j)).toReal =
      ∏ j, euclideanHeat4 t (x j + gridPoint L (k j)) := by
    rw [ENNReal.toReal_prod]
    simp only [F, ENNReal.toReal_ofReal (euclideanHeat4_nonneg _ _)]
  refine ⟨by simpa only [hReal] using ENNReal.summable_toReal hFinite, ?_⟩
  have hrhs : (∏ j, periodHeat4Real L t (x j)) = (∏ j, periodHeat4 L t (x j)).toReal :=
    (ENNReal.toReal_prod (s := Finset.univ) (f := fun j ↦ periodHeat4 L t (x j))).symm
  rw [hrhs]
  rw [← hSum, ENNReal.tsum_toReal_eq]
  · simp only [hReal]
  · exact fun k ↦ (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne

private def flattenHeatCoords (x : Fin n → Coordinates 4) : Coordinates (n * 4) :=
  fun i ↦ let j := finProdFinEquiv.symm i; x j.1 j.2

private theorem squareSum_flattenHeatCoords (x : Fin n → Coordinates 4) :
    squareSum (flattenHeatCoords x) = ∑ j, squareSum (x j) := by
  unfold squareSum
  exact (finProdFinEquiv.symm.sum_comp (fun j : Fin n × Fin 4 ↦ (x j.1 j.2) ^ 2)).trans
    (Fintype.sum_prod_type (fun j : Fin n × Fin 4 ↦ (x j.1 j.2) ^ 2))

private theorem productEuclideanHeat_eq (t : ℝ) (x : Fin n → Coordinates 4) :
    (∏ j, euclideanHeat4 t (x j)) =
      (((4 * Real.pi * t) ^ 2)⁻¹) ^ n * gaussianProfile (1 / (4 * t)) (flattenHeatCoords x) := by
  simp only [euclideanHeat4, gaussianProfile, squareSum_flattenHeatCoords, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, ← Real.exp_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem productEuclideanHeat_difference {t : ℝ} (ht : 0 < t)
    (x y : Fin n → Coordinates 4) :
    |(∏ j, euclideanHeat4 t ((x - y) j)) + (∏ j, euclideanHeat4 t ((x + y) j)) -
      2 * ∏ j, euclideanHeat4 t (x j)| ≤
      ((16 : ℝ) ^ n * (20 * (1 / (4 * t)) * (∑ j, squareSum (y j)) *
        Real.exp ((1 / (4 * t)) / 2 * (∑ j, squareSum (y j))))) *
        ∏ j, euclideanHeat4 (4 * t) (x j) := by
  let c (v : ℝ) := (((4 * Real.pi * v) ^ 2)⁻¹) ^ n
  let a := 1 / (4 * t)
  let yq := ∑ j, squareSum (y j)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 ≤ c t := by dsimp [c]; positivity
  have hEq : c t = 16 ^ n * c (4 * t) := by
    dsimp [c]
    rw [← mul_pow]
    congr 1
    have hπ := Real.pi_ne_zero
    field_simp [ht.ne', hπ]
    ring
  have hScale : (1 / (4 * (4 * t))) = a / 4 := by dsimp [a]; field_simp; ring
  simp only [productEuclideanHeat_eq, hScale]
  change |c t * gaussianProfile a (flattenHeatCoords (x - y)) +
    c t * gaussianProfile a (flattenHeatCoords (x + y)) - 2 * (c t * gaussianProfile a (flattenHeatCoords x))|
    ≤ (16 ^ n * (20 * a * yq * Real.exp (a / 2 * yq))) *
      (c (4 * t) * gaussianProfile (a / 4) (flattenHeatCoords x))
  have hsub : flattenHeatCoords (x - y) = flattenHeatCoords x - flattenHeatCoords y := rfl
  have hadd : flattenHeatCoords (x + y) = flattenHeatCoords x + flattenHeatCoords y := rfl
  rw [hsub, hadd, ← mul_add, mul_left_comm (2 : ℝ), ← mul_sub, abs_mul, abs_of_nonneg hc]
  have h := gaussianProfile_secondDifference_le ha (flattenHeatCoords x) (flattenHeatCoords y)
  rw [squareSum_flattenHeatCoords] at h
  refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
  change c t * (20 * a * yq * (Real.exp (a / 2 * yq) *
    gaussianProfile (a / 4) (flattenHeatCoords x))) = _
  rw [hEq]
  ring

/-- Actual product heat density on the compact torus, with a centered
second difference in the physical shift. The shift is given by any
Euclidean lift, so the estimate can use the shortest representatives. -/
theorem compactProductHeat4_difference {L t : ℝ} [hL : Fact (0 < L)] (ht : 0 < t)
    (x : Fin n → PAMTorus L) (y : Fin n → Coordinates 4) :
    |(∏ j, compactTorusHeat4 L t (x j - torusProjection4 L (y j))) +
      (∏ j, compactTorusHeat4 L t (x j + torusProjection4 L (y j))) -
      2 * ∏ j, compactTorusHeat4 L t (x j)| ≤
      ((16 : ℝ) ^ n * (20 * (1 / (4 * t)) * (∑ j, squareSum (y j)) *
        Real.exp ((1 / (4 * t)) / 2 * (∑ j, squareSum (y j))))) *
        ∏ j, compactTorusHeat4 L (4 * t) (x j) := by
  let z (j : Fin n) := torusRepresentative4 L (x j)
  have hz (j : Fin n) : torusProjection4 L (z j) = x j := torusProjection4_representative L _
  have hAdd (u v : Coordinates 4) :
      torusProjection4 L (u + v) = torusProjection4 L u + torusProjection4 L v := by
    funext j
    exact AddCircle.coe_add L (u j) (v j)
  let F (v : ℝ) (w : Fin n → Coordinates 4) (k : Fin n → Grid 4) :=
    ∏ j, euclideanHeat4 v (w j + gridPoint L (k j))
  have hSum (v : ℝ) (hv : 0 < v) (w : Fin n → Coordinates 4) :
      Summable (F v w) ∧ (∑' k, F v w k) =
        ∏ j, compactTorusHeat4 L v (torusProjection4 L (w j)) := by
    simpa only [F, compactTorusHeat4_projection] using prod_periodHeat4Real hL.out hv w
  obtain ⟨hSsub, hSub⟩ := hSum t ht (z - y)
  obtain ⟨hSadd, hPlus⟩ := hSum t ht (z + y)
  obtain ⟨hS, hmain⟩ := hSum t ht z
  obtain ⟨hSlarge, hLarge⟩ := hSum (4 * t) (by positivity) z
  simp only [Pi.sub_apply, torusProjection4_sub, hz] at hSub
  simp only [Pi.add_apply, hAdd, hz] at hPlus
  simp only [hz] at hmain hLarge
  let B := (16 : ℝ) ^ n * (20 * (1 / (4 * t)) * (∑ j, squareSum (y j)) *
      Real.exp ((1 / (4 * t)) / 2 * (∑ j, squareSum (y j))))
  let D (k : Fin n → Grid 4) := F t (z - y) k + F t (z + y) k - 2 * F t z k
  have hs : Summable D := (hSsub.add hSadd).sub (hS.mul_left 2)
  have hD (k : Fin n → Grid 4) : |D k| ≤ B * F (4 * t) z k := by
    let w (j : Fin n) := z j + gridPoint L (k j)
    have h := productEuclideanHeat_difference ht w y
    simpa only [D, F, w, B, Pi.sub_apply, Pi.add_apply, sub_add_eq_add_sub, add_right_comm] using h
  rw [← hSub, ← hPlus, ← hmain, ← hLarge]
  have hDsum : (∑' k, D k) =
      (∑' k, F t (z - y) k) + (∑' k, F t (z + y) k) - 2 * (∑' k, F t z k) := by
    rw [show tsum D = tsum (fun k ↦ (F t (z - y) k + F t (z + y) k) - 2 * F t z k) from rfl,
      (hSsub.add hSadd).tsum_sub (hS.mul_left 2), hSsub.tsum_add hSadd, tsum_mul_left]
  change |_ + _ - _| ≤ B * _
  rw [← hDsum]
  calc
    _ ≤ ∑' k, |D k| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k, B * F (4 * t) z k :=
      Summable.tsum_le_tsum hD (by simpa only [Real.norm_eq_abs] using hs.norm) (hSlarge.mul_left B)
    _ = _ := tsum_mul_left

end PAM4D
