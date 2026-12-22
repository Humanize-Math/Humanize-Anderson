import Critical.AlarmMorreyTest

/-! The derivative of the heat pairing against a smooth compact test
can be computed in two ways. The Gaussian at twice the time gives
an L² majorant valid in a neighbourhood of each positive time. -/
noncomputable section
namespace Critical.Shield.Alarm.Morrey
open FixedMass PAM4D MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3000


theorem scaled_mem {g : Coordinates 4 → ℝ} (t : ℝ) (hg : MemLp g 2 volume) :
    MemLp (rareScaledHeatFn t g) 2 volume :=
  (Lp.memLp (rareEuclideanHeatAtTime t (hg.toLp g))).ae_eq
    (rareEuclideanHeatAtTime_coe_of_toLp t g hg)

theorem heat_pair (u : EuclideanRealL2) (k : RareWeakPDETest) (t : ℝ) :
    ⟪u,rareEuclideanHeatAtTime t k.asLp⟫_ℝ = ∫ x, u x * rareScaledHeatFn t k.value x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rareEuclideanHeatAtTime_coe_of_toLp t k.value
    (k.smooth.continuous.memLp_of_hasCompactSupport k.compact)] with x hx
  change ⟪u x,rareEuclideanHeatAtTime t k.asLp x⟫_ℝ = _
  rw [show rareEuclideanHeatAtTime t k.asLp x = _ from hx]
  simp [mul_comm]

theorem scaled_eq (k : RareWeakPDETest) {t : ℝ} (ht : 0 < t) (x : Coordinates 4) :
    rareScaledHeatFn t k.value x = rareEuclideanHeatFn t k.asLp x := by
  rw [← rareEuclideanHeat_integral_scaled ht]
  apply integral_congr_ae
  have ha : ⇑k.asLp =ᵐ[(volume : Measure (Coordinates 4))] k.value :=
    (k.smooth.continuous.memLp_of_hasCompactSupport k.compact).coeFn_toLp
  filter_upwards [ha] with y hy
  rw [hy]

private theorem kernel_bound {s t : ℝ} (ht : 0 < t)
    (hs : s ∈ Metric.ball t (t/2)) (x : Coordinates 4) :
    euclideanHeat4 s x ≤ 16*euclideanHeat4 (2*t) x := by
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  have hl : t/2 ≤ s := by linarith
  have hu : s ≤ 2*t := by linarith
  have hp := (half_pos ht).trans_le hl
  rw [euclideanHeat4,euclideanHeat4,← mul_assoc]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  · calc
      _ ≤ ((4*Real.pi*(t/2))^2)⁻¹ := by
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hl (by positivity)) _)
      _ = _ := by field_simp; ring
  · rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (squareSum_nonneg x) (by positivity)
      (mul_le_mul_of_nonneg_left hu (by norm_num))

private theorem scaled_bound (k : RareWeakPDETest) {s t : ℝ} (ht : 0 < t)
    (hs : s ∈ Metric.ball t (t/2)) (x : Coordinates 4) :
    ‖rareScaledHeatFn s k.negativeLaplacian x‖ ≤
      16*rareScaledHeatFn (2*t) (fun y => ‖k.negativeLaplacian y‖) x := by
  have hp : 0 < s := by
    have hu := hs
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    linarith
  have ht' : 0 < 2*t := by positivity
  rw [← rareEuclideanHeat_integral_scaled hp,← rareEuclideanHeat_integral_scaled ht',
    ← integral_const_mul]
  have hi : Integrable (fun y => euclideanHeat4 (2*t) (x-y)*‖k.negativeLaplacian y‖) :=
    (((contDiff_euclideanHeat4_space _).continuous.comp
      (continuous_const.sub continuous_id)).mul k.continuous_negativeLaplacian.norm).integrable_of_hasCompactSupport
        k.hasCompactSupport_negativeLaplacian.norm.mul_left
  apply norm_integral_le_of_norm_le (hi.const_mul 16)
  exact .of_forall fun y => by
    rw [norm_mul,Real.norm_of_nonneg (euclideanHeat4_nonneg _ _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_bound ht hs _) (norm_nonneg _)

theorem derivative (u : EuclideanRealL2) (k : RareWeakPDETest) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪u,rareEuclideanHeatAtTime s k.asLp⟫_ℝ)
      (-(∫ x, u x * rareScaledHeatFn t k.negativeLaplacian x)) t := by
  let F (s : ℝ) (x : Coordinates 4) := u x * rareScaledHeatFn s k.value x
  let G (s : ℝ) (x : Coordinates 4) := u x * -rareScaledHeatFn s k.negativeLaplacian x
  let B (x : Coordinates 4) := ‖u x‖ *
    (16*rareScaledHeatFn (2*t) (fun y => ‖k.negativeLaplacian y‖) x)
  have hL : MemLp k.negativeLaplacian 2 volume :=
    k.continuous_negativeLaplacian.memLp_of_hasCompactSupport k.hasCompactSupport_negativeLaplacian
  have hB : Integrable B :=
    (Lp.memLp u).norm.integrable_mul ((scaled_mem (2*t) hL.norm).const_mul 16)
  have hF (s) : Integrable (F s) := (Lp.memLp u).integrable_mul
    (scaled_mem s (k.smooth.continuous.memLp_of_hasCompactSupport k.compact))
  have hG : Integrable (G t) := (Lp.memLp u).integrable_mul (scaled_mem t hL).neg
  have hh : HasDerivAt (fun s => ∫ x, F s x) (∫ x, G t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (x₀ := t) (F := F) (F' := G) (bound := B) (half_pos ht)
      (.of_forall fun s => (hF s).aestronglyMeasurable) (hF t)
      hG.aestronglyMeasurable (.of_forall fun x s hs => ?_) hB
      (.of_forall fun x s hs => ?_)).2
    · simp only [G,B,norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_left (scaled_bound k ht hs x) (norm_nonneg _)
    · have hp : 0 < s := by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
        linarith
      exact (rareScaledHeatFn_hasDerivAt_test k hp x).const_mul _
  have hq : (∫ x, G t x) = -(∫ x, u x * rareScaledHeatFn t k.negativeLaplacian x) := by
    simp only [G,mul_neg,integral_neg]
  rw [hq] at hh
  simp_rw [heat_pair]
  exact hh

end Critical.Shield.Alarm.Morrey

