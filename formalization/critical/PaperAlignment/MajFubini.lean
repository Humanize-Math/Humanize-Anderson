import PaperAlignment.MajPaper

/-! Taking the average over the refreshed coordinates costs at most one. -/
noncomputable section
namespace Critical.Majorant.Resampling
open MeasureTheory Filter Set Critical.Tangent.Even.Pieces
open scoped ENNReal Topology
set_option maxHeartbeats 420000

variable {α Δ : Type} [MeasurableSpace α] [MeasurableSpace Δ]
  {μ : Measure α} {ξ : Measure Δ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] {p : ℝ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {F : α × Δ → H}

theorem integrate_le (hp : 1 ≤ p) (hm : StronglyMeasurable F)
    (hi : MemLp F (ENNReal.ofReal p) (μ.prod ξ)) :
    eLpNorm (fun x => ∫ d, F (x,d) ∂ξ) (ENNReal.ofReal p) μ ≤
      eLpNorm F (ENNReal.ofReal p) (μ.prod ξ) := by
  let G x := ∫ d, F (x,d) ∂ξ
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have h₀ := (ENNReal.ofReal_pos.mpr hp').ne'
  have h₁ := ENNReal.ofReal_ne_top (r := p)
  have hg : StronglyMeasurable G := hm.integral_prod_right'
  have hk : Integrable (fun z => ‖F z‖ ^ p) (μ.prod ξ) := by
    simpa only [ENNReal.toReal_ofReal hp'.le] using
      (integrable_norm_rpow_iff hm.aestronglyMeasurable h₀ h₁).mpr hi
  have hh : ∀ᵐ x ∂μ, ‖G x‖ ^ p ≤ ∫ d, ‖F (x,d)‖ ^ p ∂ξ := by
    filter_upwards [hk.prod_right_ae] with x hx
    have hu := (moment_mean hp (F := fun d => ‖F (x,d)‖)
      (hm.norm.measurable.comp measurable_prodMk_left) (fun d => norm_nonneg _) hx).2
    have hz : ‖G x‖ ≤ moment ξ p (fun d => ‖F (x,d)‖) :=
      (norm_integral_le_integral_norm _).trans hu
    refine (Real.rpow_le_rpow (norm_nonneg _) hz hp'.le).trans_eq ?_
    unfold moment
    rw [one_div,Real.rpow_inv_rpow (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hp'.ne']
  have hi' : Integrable (fun x => ‖G x‖ ^ p) μ := by
    refine hk.integral_prod_left.mono' (hg.norm.measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hh] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx
  have hG : MemLp G (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hg.aestronglyMeasurable h₀ h₁, ENNReal.toReal_ofReal hp'.le]
    exact hi'
  rw [hG.eLpNorm_eq_integral_rpow_norm h₀ h₁, hi.eLpNorm_eq_integral_rpow_norm h₀ h₁,
    ENNReal.toReal_ofReal hp'.le]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg
    (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) ?_ (by positivity))
  exact (integral_mono_ae hi' hk.integral_prod_left hh).trans_eq (integral_prod _ hk).symm

end Critical.Majorant.Resampling
