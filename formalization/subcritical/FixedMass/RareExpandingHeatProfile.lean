import FixedMass.RareHeatKernelLimit
import FixedMass.RareRayleighDilationBall
import PAM4D.CompactHeatTail

/-! Gaussian domination and pointwise convergence of actual centered
periodic heat-vector profiles on expanding tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def rareExpandingHeatProfile (L t : ℝ) (x y : Coordinates 4) : ℝ :=
  (centeredFundamentalCell4 L).indicator (fun y => periodHeat4Real L t (x-y)) y

theorem measurable_rareExpandingHeatProfile (L t : ℝ) (x : Coordinates 4) :
    Measurable (rareExpandingHeatProfile L t x) :=
  ((periodHeat4Real_measurable L t).comp (measurable_const.sub measurable_id)).indicator
    (centeredFundamentalCell4_measurable L)

theorem rareExpandingHeatProfile_nonneg (L t : ℝ) (x y : Coordinates 4) :
    0 ≤ rareExpandingHeatProfile L t x y :=
  indicator_nonneg (fun _ _ => periodHeat4Real_nonneg _ _ _) _

theorem tendsto_rareExpandingHeatProfile {L t : ℕ → ℝ} {a : ℝ}
    (hL : Tendsto L atTop atTop) (ht : Tendsto t atTop (𝓝 a)) (ha : 0 < a) (x y : Coordinates 4) :
    Tendsto (fun n => rareExpandingHeatProfile (L n) (t n) x y) atTop (𝓝 (euclideanHeat4 a (x-y))) := by
  refine (tendsto_periodHeat4Real_of_growing_period_and_time hL ht ha (x-y)).congr' ?_
  filter_upwards [eventually_mem_centeredFundamentalCell4_of_tendsto hL y] with n hn
  rw [rareExpandingHeatProfile,indicator_of_mem hn]

private theorem torusProjection4_norm_le_inf (L : ℝ) [Fact (0 < L)] (x : Coordinates 4) :
    dist (torusProjection4 L x) 0 ≤ ‖x‖ := by
  apply (dist_pi_le_iff (norm_nonneg _)).2
  intro i
  change dist ((x i : ℝ) : AddCircle L) 0 ≤ _
  rw [dist_zero_right]
  exact (QuotientAddGroup.norm_mk_le_norm : ‖((x i : ℝ) : AddCircle L)‖ ≤ ‖x i‖).trans
    (norm_le_pi_norm x i)

private theorem rare_heat_norm_sq_sum_le (y : Coordinates 4) : squareSum y ≤ 4*‖y‖^2 := by
  unfold squareSum
  calc
    _ ≤ ∑ i : Fin 4, ‖y‖^2 := Finset.sum_le_sum fun i _ => by
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg (y i)) (norm_le_pi_norm y i) 2
    _ = _ := by simp [nsmul_eq_mul]

set_option maxHeartbeats 1300000 in
theorem exists_rareExpandingHeatProfile_gaussian_bound {a : ℝ} (ha : 0 < a) (x : Coordinates 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L t : ℝ}, 1 ≤ L → a/2 ≤ t → t ≤ 2*a → ∀ y : Coordinates 4,
      rareExpandingHeatProfile L t x y ≤ B*gaussianProfile (1/(128*a)) y := by
  obtain ⟨C,hC,hUniform⟩ := periodHeat4Real_uniform
  let D := C*(a⁻¹^2+1)
  let B := 4*D*Real.exp (‖x‖^2/(16*a))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro L t hL ht₀ ht₁ y
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  letI : Fact (0 < L) := ⟨hL₀⟩
  have ht : 0 < t := (half_pos ha).trans_le ht₀
  let d := max (‖y‖-‖x‖) 0
  have hd : 0 ≤ d := le_max_right _ _
  by_cases hy : y ∈ centeredFundamentalCell4 L
  · have hAdd : torusProjection4 L (x-y) = torusProjection4 L x-torusProjection4 L y := by
      ext i
      exact AddCircle.coe_sub L (x i) (y i)
    have hDist : d ≤ dist (torusProjection4 L (x-y)) 0 := by
      refine max_le ?_ dist_nonneg
      have h := dist_triangle (torusProjection4 L y) (torusProjection4 L x) 0
      have hx := torusProjection4_norm_le_inf L x
      rw [rareCenteredProjection_dist_zero L hy] at h
      rw [hAdd,← sub_self (torusProjection4 L y),dist_sub_right,dist_comm]
      linarith only [h,hx]
    have hTail := compactTorusHeat4_tail_density ht hd hDist
    rw [compactTorusHeat4_projection,compactTorusHeat4_projection] at hTail
    have hDouble : periodHeat4Real L (2*t) (x-y) ≤ D := by
      have h1 : (2*t)⁻¹ ≤ a⁻¹ := inv_anti₀ ha (by linarith only [ht₀])
      have h2 : L⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hL
      exact (hUniform hL₀ (mul_pos (by norm_num) ht) _).trans (mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ (by positivity) h1 2)
          (by simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr hL₀.le) h2 4)) hC)
    have hTime : -(d^2)/(8*t) ≤ -(d^2)/(16*a) := by
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg d) (by positivity) (by linarith only [ht₁])
    have hNy : ‖y‖ ≤ d+‖x‖ := by have := le_max_left (‖y‖-‖x‖) (0:ℝ); linarith only [this]
    have hSq := pow_le_pow_left₀ (norm_nonneg y) hNy 2
    have hArg : -(d^2)/(16*a) ≤ (‖x‖^2-squareSum y/8)/(16*a) := by
      apply (div_le_div_iff_of_pos_right (show 0 < 16*a by positivity)).2
      nlinarith only [hSq,rare_heat_norm_sq_sum_le y,sq_nonneg (d-‖x‖)]
    rw [rareExpandingHeatProfile,indicator_of_mem hy]
    calc
      _ ≤ 4*Real.exp (-(d^2)/(8*t))*periodHeat4Real L (2*t) (x-y) := hTail
      _ ≤ 4*Real.exp (-(d^2)/(8*t))*D := mul_le_mul_of_nonneg_left hDouble (by positivity)
      _ ≤ 4*Real.exp ((‖x‖^2-squareSum y/8)/(16*a))*D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hTime.trans hArg)) (by norm_num)) hD
      _ = _ := by
        have h : (‖x‖^2-squareSum y/8)/(16*a) = ‖x‖^2/(16*a)-(1/(128*a))*squareSum y := by
          field_simp [ha.ne'] <;> ring
        rw [h,Real.exp_sub]
        unfold B gaussianProfile
        rw [neg_mul,Real.exp_neg,div_eq_mul_inv]
        ring
  · rw [rareExpandingHeatProfile,indicator_of_not_mem hy]
    dsimp only [gaussianProfile,B]
    positivity

end FixedMass
