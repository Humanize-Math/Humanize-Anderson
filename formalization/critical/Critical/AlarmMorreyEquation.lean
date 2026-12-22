import Critical.AlarmMorreyDerivative

/-! Test the equation against a positive-time heat convolution.
The L² source is estimated by contractivity. The L¹ source costs
the uniform norm of that convolution. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3000


variable {u F : EuclideanRealL2} {H : Coordinates 4 → ℝ} {a s A β : ℝ}

theorem tested (hH : Integrable H)
    (h : hasWeakNegativeLaplacian4 u (fun x => F x + H x))
    (k : RareWeakPDETest) (hs : 0 < s) :
    (∫ x, u x * rareScaledHeatFn s k.negativeLaplacian x) =
      ⟪F,rareEuclideanHeatAtTime s k.asLp⟫_ℝ + (∫ x, H x * rareScaledHeatFn s k.value x) := by
  let g := rareScaledHeatFn s k.value
  have hc := (euclideanHeat4_integrable hs).locallyIntegrable
  have he : rareStrongNegLaplacian g = rareScaledHeatFn s k.negativeLaplacian := by
    rw [show g = _ from rareScaledHeatFn_eq_rareMollify hs k.value,
      rareStrongNegLaplacian_rareMollify k.smooth k.compact hc,
      rareStrongNegLaplacian_eq_test k,rareScaledHeatFn_eq_rareMollify hs _]
  have hg : ContDiff ℝ ∞ g := by
    rw [show g = _ from rareScaledHeatFn_eq_rareMollify hs k.value]
    exact continuousDiff_rareMollify k.smooth k.compact hc
  obtain ⟨B,hB⟩ := k.compact.exists_bound_of_continuous k.smooth.continuous
  rw [← he,heat_pair]
  refine bounded_test (Lp.memLp u) (Lp.memLp F) hH h hg
    (scaled_mem _ (k.smooth.continuous.memLp_of_hasCompactSupport k.compact))
    (rareScaledHeatFn_bound s k.value hB) ?_ ?_
  · intro j
    rw [show g = _ from rareScaledHeatFn_eq_rareMollify hs k.value,
      rareDirectionalDerivative_rareMollify k.smooth k.compact hc,← rareScaledHeatFn_eq_rareMollify hs]
    exact scaled_mem _ ((rareDirectionalDerivative_contDiff k.smooth _).continuous.memLp_of_hasCompactSupport
      (k.compact.fderiv_apply (𝕜 := ℝ) _))
  · rw [he]
    exact scaled_mem _ (k.continuous_negativeLaplacian.memLp_of_hasCompactSupport
      k.hasCompactSupport_negativeLaplacian)

theorem power_bound {α M : ℝ} (hα : 0 < α) (ht : α ≤ 1) (hm : 0 ≤ M)
    (h : ∀ (y : Coordinates 4) {r : ℝ}, 0 < r →
      (∫ t in Metric.closedBall y r, (u t)^2) ≤ M*r^(2*α)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {s : ℝ}, 0 < s → ∀ x, ‖rareEuclideanHeatFn s u x‖ ≤ B*s^(α/2-1) := by
  obtain ⟨C,hC,hb⟩ := exists_rareEuclideanHeat_pointwise_of_morrey
  refine ⟨_,Real.sqrt_nonneg (C*M),fun {s} hs x => ?_⟩
  have hh := hb u hα.le ht hm h x (Real.sqrt_pos.mpr hs)
  rw [Real.sq_sqrt hs.le,Real.sqrt_eq_rpow s,← Real.rpow_mul hs.le,
    show (1:ℝ)/2*α = α/2 by ring,← Real.rpow_sub_one hs.ne'] at hh
  exact hh

private theorem close_bound (hA : ∀ {s : ℝ}, 0 < s → ∀ x, ‖rareEuclideanHeatFn s u x‖ ≤ A*s^(β-1))
    (ha : 0 < a) (hs : a ≤ s) (k : RareWeakPDETest) (x : Coordinates 4) :
    ‖rareScaledHeatFn s k.value x‖ ≤ A*s^(β-1) + (4*Real.pi*a)⁻¹ * ‖k.asLp-u‖ := by
  have hp := ha.trans_le hs
  rw [scaled_eq k hp]
  have hl := rareEuclideanHeat_pointwise_L2 hp (k.asLp-u) x
  rw [rareEuclideanHeatFn_sub hp,norm_sub_rev] at hl
  refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hA hp x) (hl.trans ?_))
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_left hs (by positivity))) (norm_nonneg _)

theorem source_bound (hH : Integrable H)
    (h : hasWeakNegativeLaplacian4 u (fun x => F x + H x))
    (hA : ∀ {s : ℝ}, 0 < s → ∀ x, ‖rareEuclideanHeatFn s u x‖ ≤ A*s^(β-1))
    (ha : 0 < a) (hs : a ≤ s) (k : RareWeakPDETest) :
    (∫ x, u x * rareScaledHeatFn s k.negativeLaplacian x) ≤
      ‖F‖*‖k.asLp‖ + (∫ x, ‖H x‖) * ((4*Real.pi*a)⁻¹ * ‖k.asLp-u‖) +
        ((∫ x, ‖H x‖)*A)*s^(β-1) := by
  rw [tested hH h k (ha.trans_le hs)]
  have he : ‖rareEuclideanHeatAtTime s k.asLp‖ ≤ ‖k.asLp‖ :=
    ((rareEuclideanHeatAtTime s).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (rareEuclideanHeatAtTime_norm_le s)
        (norm_nonneg _)).trans_eq (one_mul _))
  have hi := (real_inner_le_norm F _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg F))
  have hb : (∫ x, H x * rareScaledHeatFn s k.value x) ≤
      (∫ x, ‖H x‖)*(A*s^(β-1) + (4*Real.pi*a)⁻¹ * ‖k.asLp-u‖) := by
    rw [← integral_mul_const]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le
      (hH.norm.mul_const _) (.of_forall fun x => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (close_bound hA ha hs k x) (norm_nonneg _)
  linarith only [hi,hb]

end Critical.Shield.Alarm.Morrey

