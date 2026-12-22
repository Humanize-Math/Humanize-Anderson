import Critical.AnnulusFreeOffset
import Critical.AnnulusFreeTile
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Metric
open scoped ENNReal NNReal FixedMass
local instance arcGreenOffsetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {B : ℝ} {Y : Γ → Ω → ℝ}

theorem cells_at {n : ℕ} [NeZero n] (x : UnitTorus) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ i : Cell n, dist x (tile t i) < (1/(n:ℝ))/2 := by
  filter_upwards [cells_ae (n:=n) x] with t ht
  obtain ⟨i,hi⟩ := ht
  have he : unitScreeningGridCentre n 0 = 0 := by
    have hh := grid_add (0 : Cell n) 0
    rw [add_zero] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  refine ⟨-i,?_⟩
  rw [← dist_add_right _ _ (unitScreeningGridCentre n i),tile,add_assoc,←grid_add,
    neg_add_cancel,he,add_zero,dist_comm]
  exact mem_ball.mp hi

theorem average_bill_ae [IsProbabilityMeasure ν] [SFinite μ]
    (hm : Measurable (Function.uncurry Y)) (hn : 0 ≤ B)
    (hy : ∀ᵐ t ∂ν, eLpNorm (Y t) 128 μ ≤ ENNReal.ofReal B) :
    Bill μ (fun z => ∫ t, Y t z ∂ν) B := by
  refine ⟨hn,hm.stronglyMeasurable.integral_prod_left.measurable,?_⟩
  refine (ENNReal.rpow_le_rpow_iff (show (0:ℝ)<128 by norm_num)).mp ?_
  rw [power_formula]
  have hi (z : Ω) : Measurable (fun t => Y t z) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have he (z : Ω) : ‖∫ t, Y t z ∂ν‖ₑ ^ (128:ℝ) ≤
      ∫⁻ t, ‖Y t z‖ₑ ^ (128:ℝ) ∂ν := by
    rw [← power_formula (fun t => Y t z)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hi z).aestronglyMeasurable
  refine (lintegral_mono he).trans ?_
  have h : Measurable (Function.uncurry (fun t z => ‖Y t z‖ₑ ^ (128:ℝ))) :=
    hm.enorm.pow_const _
  rw [← lintegral_lintegral_swap (μ:=ν) (ν:=μ) h.aemeasurable]
  have ht : ∀ᵐ t ∂ν, (∫⁻ z, ‖Y t z‖ₑ ^ (128:ℝ) ∂μ) ≤
      (ENNReal.ofReal B)^(128:ℝ) := by
    filter_upwards [hy] with t ht
    rw [← power_formula (Y t)]
    exact ENNReal.rpow_le_rpow ht (by norm_num)
  exact (lintegral_mono_ae ht).trans_eq (by simp)

end Critical.Tangent.FreeSum
