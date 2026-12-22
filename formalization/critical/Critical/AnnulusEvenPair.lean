import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.Tangent.Even
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 165000

variable {α H : Type} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure α} {k : ℕ} {Y N : α → ℝ} {a : H} {U : α → H} {D : ℝ}

def pairCost (k : ℕ) := 1 + Region.gaussianCost k

theorem pairCost_one (k : ℕ) : 1 ≤ pairCost k := le_add_of_nonneg_right (Region.gaussianCost_nn _)

theorem primitive (hk : k ≠ 0) (b : Region μ Y N U) (hr : b.Regular)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) (hY : Bound μ (2*k) Y D) :
    Bound μ (2*k) (fun z => N z • U z) (pairCost k * D) := by
  have hp := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hk
  have hy : (fun z => Y z ^ (2*k)) = (fun z => ‖Y z‖ ^ (2*k)) := by
    funext z
    rw [Real.norm_eq_abs,pow_mul,pow_mul,sq_abs]
  have hc : Integrable (fun z => Y z ^ (2*k)) μ := hy.symm ▸ hY.mem.integrable_norm_pow hp
  obtain ⟨hu,hb⟩ := b.primitive_even hk hr hi hc
  have ha := ((hr.2.1.aestronglyMeasurable (μ:=μ)).smul hr.2.2.1)
  have he : (fun z => ‖N z • U z‖ ^ (2*k)) =
      (fun z => ‖N z‖ ^ (2*k) * ‖U z‖ ^ (2*k)) := by
    funext z; rw [norm_smul,mul_pow]
  have hh := pairCost_one k
  refine Bound.of_moment hp (mul_nonneg (zero_le_one.trans hh) hY.pos) ha ?_ ?_
  · rw [he]; exact hu
  rw [he,mul_pow]
  refine hb.trans (mul_le_mul ?_ ?_ ?_ (pow_nonneg (zero_le_one.trans hh) _))
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hh hp)
  · rw [hy]; exact hY.moment hp
  rw [hy]; exact integral_nonneg fun _ => by positivity

theorem pair (hk : k ≠ 0) (b : Region μ Y N U) (hr : b.Regular)
    (hi : ∀ v, ‖b.includeLocal v‖ = ‖v‖) (hY : Bound μ (2*k) Y D)
    (ha : ‖a‖ = 1) (c : ℝ) :
    Bound μ (2*k) (fun z => c • (Y z • a - N z • U z)) (‖c‖ * (D + pairCost k * D)) := by
  have hu := primitive hk b hr hi hY
  have hf : Bound μ (2*k) (fun z => Y z • a) D := by
    refine hY.major (hY.measured.smul aestronglyMeasurable_const) ?_
    exact .of_forall fun z => by rw [norm_smul,ha,mul_one]
  exact (hf.sub hu (mul_ne_zero (by decide) hk)).scale c

end Critical.Tangent.Even
