import FixedMass.Talenti
import FixedMass.TalentiBubble

/-!
# Optimality in the inhomogeneous Sobolev space H¹(ℝ⁴)

For W = 1 + |x|² use uₜ = 1 / (W (1 + tW)), with t > 0. The extra
factor gives L² integrability at infinity. Its fourth power converges in
integral to W⁻⁴ and its gradient energy is at most 4 ∫ (W⁻³ - W⁻⁴).
Thus the sharpness argument uses H¹ competitors throughout.
-/

open Filter MeasureTheory PAM4D Set
open scoped Topology

namespace FixedMass

private theorem opt_weight_pos (x : Coordinates 4) : 0 < talentiWeight x :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem talentiBubble_memLp {t : ℝ} (ht : 0 < t) :
    MemLp (talentiBubble t) 2 volume := by
  have hc := (talentiBubble_contDiff ht).continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply (talentiWeight_four.1.const_mul (t⁻¹ ^ 2)).mono'
    (hc.pow 2).aestronglyMeasurable
  filter_upwards with x
  have hw := opt_weight_pos x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  unfold talentiBubble
  calc
    _ ≤ ((talentiWeight x)⁻¹ / (t * talentiWeight x)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (le_add_of_nonneg_left zero_le_one)) _
    _ = _ := by field_simp; ring

private theorem opt_grad_bound {t : ℝ} (ht : 0 < t) (x : Coordinates 4) :
    (∑ i, (talentiBubbleGrad t i x)^2) ≤
      4 * ((talentiWeight x ^ 3)⁻¹ - (talentiWeight x ^ 4)⁻¹) := by
  have hw := opt_weight_pos x
  have h : (1 + 2*t*talentiWeight x) / (1 + t*talentiWeight x)^2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg (t * talentiWeight x)]
  calc
    _ ≤ ∑ i, 4 * (x i)^2 / (talentiWeight x)^4 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [talentiBubbleGrad, mul_pow]
      refine (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) h)).trans_eq ?_
      ring
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.mul_sum,
        show (∑ i, (x i)^2) = talentiWeight x - 1 by unfold talentiWeight; ring]
      field_simp
      ring

private theorem opt_grad_integrable :
    Integrable (fun x : Coordinates 4 ↦
      4 * ((talentiWeight x ^ 3)⁻¹ - (talentiWeight x ^ 4)⁻¹)) :=
  (talentiWeight_three.1.sub talentiWeight_four.1).const_mul 4

theorem talentiBubbleGrad_memLp {t : ℝ} (ht : 0 < t) (i : Fin 4) :
    MemLp (talentiBubbleGrad t i) 2 volume := by
  have hw : Continuous talentiWeight := by unfold talentiWeight; fun_prop
  have hc : Continuous (talentiBubbleGrad t i) := by
    unfold talentiBubbleGrad
    exact ((continuous_const.mul (continuous_apply i)).div (hw.pow 2)
      (fun x ↦ pow_ne_zero _ (opt_weight_pos x).ne')).mul
      ((continuous_const.add (continuous_const.mul hw)).div
        ((continuous_const.add (continuous_const.mul hw)).pow 2)
        (fun x ↦ pow_ne_zero _ (add_pos zero_lt_one (mul_pos ht (opt_weight_pos x))).ne'))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply opt_grad_integrable.mono' (hc.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact le_trans (Finset.single_le_sum (f := fun j ↦ (talentiBubbleGrad t j x)^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) (opt_grad_bound ht x)

theorem talentiBubble_energy {t : ℝ} (ht : 0 < t) :
    gradientEnergy4 (talentiBubbleGrad t) ≤ 4 * Real.pi ^ 2 / 3 := by
  have hi (i : Fin 4) : Integrable (fun x ↦ (talentiBubbleGrad t i x)^2) :=
    (memLp_two_iff_integrable_sq (talentiBubbleGrad_memLp ht i).aestronglyMeasurable).mp
      (talentiBubbleGrad_memLp ht i)
  rw [gradientEnergy4, ← integral_finset_sum _ (fun i _ ↦ hi i)]
  refine (integral_mono (integrable_finset_sum _ (fun i _ ↦ hi i))
    opt_grad_integrable (opt_grad_bound ht)).trans_eq ?_
  rw [integral_const_mul, integral_sub talentiWeight_three.1 talentiWeight_four.1,
    talentiWeight_three.2, talentiWeight_four.2]
  ring

theorem talentiBubble_fourth_tendsto :
    Tendsto (fun t ↦ ∫ x, (talentiBubble t x)^4) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  rw [← talentiWeight_four.2]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (talentiWeight x ^ 4)⁻¹) ?_ ?_ talentiWeight_four.1 ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((talentiBubble_contDiff ht).continuous.pow 4).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    filter_upwards with x
    have hw := opt_weight_pos x
    rw [Real.norm_of_nonneg (by positivity), ← inv_pow]
    unfold talentiBubble
    exact pow_le_pow_left₀ (by positivity)
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) _
  · filter_upwards with x
    have h : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [talentiBubble, zero_mul, add_zero, div_one, inv_pow] using
      ((tendsto_const_nhds (x := (talentiWeight x)⁻¹)).div
        (tendsto_const_nhds.add (h.mul_const (talentiWeight x)))
        (by simp : (1 : ℝ) + 0 * talentiWeight x ≠ 0)).pow 4

/-- No larger coefficient works, even for the smooth H¹ test family above. -/
theorem sobolev_four_constant_le {C : ℝ}
    (hC : ∀ (u : Coordinates 4 → ℝ) (du : Fin 4 → Coordinates 4 → ℝ),
      MemLp u 2 volume → (∀ i, MemLp (du i) 2 volume) → hasWeakGradient4 u du →
      C * Real.sqrt (∫ x, (u x)^4) ≤ gradientEnergy4 du) :
    C ≤ Real.sqrt sobolevSq := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt (Real.pi^2 / 6))
  have he : Real.sqrt sobolevSq * Real.sqrt (Real.pi^2 / 6) = 4 * Real.pi^2 / 3 := by
    unfold sobolevSq
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [he]
  apply le_of_tendsto (talentiBubble_fourth_tendsto.sqrt.const_mul C)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hC _ _ (talentiBubble_memLp ht) (talentiBubbleGrad_memLp ht)
    (talentiBubble_weak ht)).trans (talentiBubble_energy ht)

/-- The greatest admissible constant in the four-dimensional H¹ inequality. -/
theorem sobolev_four_best_constant :
    IsGreatest {C : ℝ | ∀ (u : Coordinates 4 → ℝ) (du : Fin 4 → Coordinates 4 → ℝ),
      MemLp u 2 volume → (∀ i, MemLp (du i) 2 volume) → hasWeakGradient4 u du →
      C * Real.sqrt (∫ x, (u x)^4) ≤ gradientEnergy4 du}
      (Real.sqrt (32 * Real.pi^2 / 3)) :=
  ⟨fun u du hu hd hw ↦ (talenti_sharp_sobolev_four u du hu hd hw).2,
    fun _ hC ↦ sobolev_four_constant_le hC⟩

end FixedMass
