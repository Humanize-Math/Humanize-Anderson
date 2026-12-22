import PaperAlignment.RealFiniteSlice

/-! The two nonnegative pieces have separate finite integrals in space-time. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

theorem scalar_lead (hQ : Q ∈ interior) : 0 < lead Q :=
  div_pos (by positivity) (tensor_positive hQ)

theorem nonnegative_product {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α → β → ℝ}
    (hm : Measurable (Function.uncurry F))
    (h : ∀ᵐ a ∂μ, Integrable (F a) ν ∧ ∀ b, 0 ≤ F a b)
    (hi : Integrable (fun a => ∫ b, F a b ∂ν) μ) :
    Integrable (Function.uncurry F) (μ.prod ν) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨h.mono fun _ ha => ha.1,?_⟩
  apply hi.congr
  filter_upwards [h] with a ha
  exact integral_congr_ae (.of_forall fun b => (Real.norm_of_nonneg (ha.2 b)).symm)

theorem hot_total (hQ : Q ∈ interior) :
    Integrable (Function.uncurry (hot m Q)) ((volume.restrict (Ioc 0 1)).prod volume) := by
  have hm := (blend m).smooth.continuous.measurable
  have hd := (dual_cont Q).measurable
  refine nonnegative_product ?_ ?_ ?_
  · unfold Function.uncurry hot localHeat
    apply (hm.comp measurable_snd).mul
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ⟨hot_int m Q ht.1,fun x => (hot_bounds m Q ht.1 x).1⟩
  have hi : Integrable (traceAt (lo m) Q) (volume.restrict (Ioc 0 1)) :=
    (low_time m le_rfl (interior_cube hQ)).1
  apply (hi.const_mul (lead Q)⁻¹).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [hot_trace m hQ ht.1,inv_mul_cancel_left₀ (scalar_lead hQ).ne']

theorem cold_total (hQ : Q ∈ interior) :
    Integrable (Function.uncurry (cold m Q)) ((volume.restrict (Ioi 1)).prod volume) := by
  have hm := (blend m).smooth.continuous.measurable
  have hd := (dual_cont Q).measurable
  refine nonnegative_product ?_ ?_ ?_
  · unfold Function.uncurry cold hot localHeat
    apply ((hm.comp measurable_snd).mul (measurable_fst.inv)).sub
    apply (hm.comp measurable_snd).mul
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    exact ⟨((density_int (blend m)).mul_const _).sub (hot_int m Q hp),
      fun x => sub_nonneg.mpr (hot_bounds m Q hp x).2⟩
  have hi : Integrable (traceAt (hi m) Q) (volume.restrict (Ioi 1)) :=
    (high_time m le_rfl (interior_cube hQ)).1
  apply (hi.const_mul (lead Q)⁻¹).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [cold_trace m hQ (zero_lt_one.trans ht),inv_mul_cancel_left₀ (scalar_lead hQ).ne']

end Critical.TwoLoop.Return.FinitePart
end
