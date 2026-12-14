import FixedMass.RareHeatTestEquation

/-! The derivative of the heat quadratic form is bounded by the
actual Euclidean gradient energy. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

set_option maxHeartbeats 850000

theorem rareScaledHeatFn_eq_rareMollify {t : ℝ} (ht : 0 < t) (f : Coordinates 4 → ℝ) :
    rareScaledHeatFn t f = rareMollify f (euclideanHeat4 t) := by
  funext x
  rw [← rareEuclideanHeat_integral_scaled ht]
  have h := integral_sub_left_eq_self (fun y => euclideanHeat4 t y*f (x-y))
    (volume : Measure (Coordinates 4)) x
  simpa only [rareMollify,sub_sub_cancel] using h

theorem integral_mul_rareScaledHeatFn_le_square (t : ℝ) (g : Coordinates 4 → ℝ)
    (hg : MemLp g 2 volume) : (∫ x,g x*rareScaledHeatFn t g x) ≤ ∫ x,(g x)^2 := by
  let u := hg.toLp g
  let H := rareEuclideanHeatAtTime t
  have hLeft : (∫ x,g x*rareScaledHeatFn t g x) = ⟪u,H u⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,rareEuclideanHeatAtTime_coe_of_toLp t g hg] with x hx hHx
    change g x*rareScaledHeatFn t g x = ⟪u x,H u x⟫_ℝ
    rw [hx,hHx]
    simp [mul_comm]
  have hRight : (∫ x,(g x)^2) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    change (g x)^2 = ⟪u x,u x⟫_ℝ
    rw [hx]
    simp [pow_two]
  rw [hLeft,hRight]
  have hu : ‖H u‖ ≤ ‖u‖ := (H.le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le t) (norm_nonneg u))
  calc
    ⟪u,H u⟫_ℝ ≤ ‖u‖*‖H u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖*‖u‖ := mul_le_mul_of_nonneg_left hu (norm_nonneg u)
    _ = ‖u‖^2 := (pow_two _).symm

theorem rare_heat_laplacian_form_le_gradient (k : RareWeakPDETest)
    {t : ℝ} (ht : 0 < t) : (∫ x,k.value x*rareScaledHeatFn t k.negativeLaplacian x) ≤
      gradientEnergy4 (fun i => rareDirectionalDerivative (Pi.single i (1 : ℝ)) k.value) := by
  let e (i : Fin 4) : Coordinates 4 := Pi.single i 1
  let g (i : Fin 4) := rareDirectionalDerivative (e i) k.value
  let h (i : Fin 4) := rareDirectionalDerivative (e i) (g i)
  let G (i : Fin 4) := rareScaledHeatFn t (g i)
  have hg (i : Fin 4) : ContDiff ℝ ∞ (g i) := rareDirectionalDerivative_contDiff k.smooth _
  have hgc (i : Fin 4) : HasCompactSupport (g i) := k.compact.fderiv_apply (𝕜 := ℝ) _
  have hh (i : Fin 4) : ContDiff ℝ ∞ (h i) := rareDirectionalDerivative_contDiff (hg i) _
  have hhc (i : Fin 4) : HasCompactSupport (h i) := (hgc i).fderiv_apply (𝕜 := ℝ) _
  have hLoc : LocallyIntegrable (euclideanHeat4 t) volume := (euclideanHeat4_integrable ht).locallyIntegrable
  have hG (i : Fin 4) : ContDiff ℝ ∞ (G i) := by
    rw [show G i = _ from rareScaledHeatFn_eq_rareMollify ht (g i)]
    exact continuousDiff_rareMollify (hg i) (hgc i) hLoc
  have hD (i : Fin 4) : rareDirectionalDerivative (e i) (G i) = rareScaledHeatFn t (h i) := by
    rw [show G i = _ from rareScaledHeatFn_eq_rareMollify ht (g i),
      rareDirectionalDerivative_rareMollify (hg i) (hgc i) hLoc,rareScaledHeatFn_eq_rareMollify ht]
  have hLap (y : Coordinates 4) : k.negativeLaplacian y = -(∑ i, h i y) := by
    rw [← rareStrongNegLaplacian_eq_test]
    rfl
  have hSum (x : Coordinates 4) : rareScaledHeatFn t k.negativeLaplacian x =
      -(∑ i, rareDirectionalDerivative (e i) (G i) x) := by
    simp only [← rareEuclideanHeat_integral_scaled ht,hD,hLap,mul_neg,Finset.mul_sum,integral_neg]
    rw [integral_finset_sum]
    intro i _
    exact (((contDiff_euclideanHeat4_space t).continuous.comp
      (continuous_const.sub continuous_id)).mul (hh i).continuous).integrable_of_hasCompactSupport
      ((hhc i).mul_left)
  have hInt (i : Fin 4) : Integrable (fun x => k.value x*rareDirectionalDerivative (e i) (G i) x) :=
    (k.smooth.continuous.mul (rareDirectionalDerivative_contDiff (hG i) _).continuous).integrable_of_hasCompactSupport
      k.compact.mul_right
  simp_rw [hSum,mul_neg,Finset.mul_sum,integral_neg]
  rw [integral_finset_sum _ (fun i _ => hInt i),← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  change -(∫ x,k.value x*rareDirectionalDerivative (e i) (G i) x) ≤ ∫ x,(g i x)^2
  have hEq : -(∫ x,k.value x*rareDirectionalDerivative (e i) (G i) x) =
      ∫ x,g i x*G i x := by
    have hParts' := integral_directionalDerivative_mul_test_eq (hG i) k.smooth k.compact (e i)
    simpa only [g,mul_comm] using hParts'.symm
  rw [hEq]
  exact integral_mul_rareScaledHeatFn_le_square t _ ((hg i).continuous.memLp_of_hasCompactSupport (hgc i))

end FixedMass
