import PaperAlignment.KineticHeatCost
import FixedMass.RareWeakHeatTest
import FixedMass.RareWeakPotentialTestProduct
import FixedMass.RareGeometricRateLimits

/-! Limit of selected effective potentials on each fixed real test.
No bound on the size of the limiting potential is used. -/
noncomputable section
namespace Critical.Shield.Alarm.Weighted
open Filter MeasureTheory PAM4D FixedMass Set Function
open scoped ENNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

variable {t η : ℕ → ℝ} {S : ℕ → RealOp} {h : EuclideanRealL2}


theorem UniformError.test_limit (hs : UniformError S h t η) (k : RareWeakPDETest)
    (ht : Tendsto t atTop (𝓝 0)) {Q q : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q)
    (hq' : q < 1) (hp : ∀ j, 0 ≤ η j) (hu : ∀ j, η j ≤ Q*q^j) :
    Tendsto (fun j => ⟪S j k.asLp,k.asLp⟫_ℝ) atTop (𝓝 (∫ x, h x * (k.value x*k.asLp x))) := by
  obtain ⟨C,p,hC,hh⟩ := hs
  obtain ⟨A,hA⟩ := test_bounded k
  have he := tendsto_rare_geometric_polynomial_power η hp hQ hq hq' (by norm_num : (0:ℝ) < 2) hu p
  have hm := ((he.const_mul C).mul_const A).mul_const A
  simp only [Real.rpow_two,mul_zero,zero_mul] at hm
  refine (heat_test_product h k ht).congr_dist
    (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hm)
  rw [dist_comm,dist_eq_norm]
  exact (hh n _ _ _ _ hA hA).trans_eq (by ring)

end Critical.Shield.Alarm.Weighted
