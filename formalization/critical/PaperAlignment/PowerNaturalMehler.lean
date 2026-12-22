import PaperAlignment.PowerNaturalOU
import Critical.AnnulusStamp

noncomputable section
namespace Critical.Tangent.Turn
open MeasureTheory ProbabilityTheory PAM4D Filter
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 620000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y : α → ℝ} (r : Turn μ ρ)
    {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} (W : WhiteNoiseLaw ν ρ)
local notation "L₀" => Lp ℝ 2 ν

/-- Conditional second moment in the angular parametrization of Mehler's formula. -/
def mehlerRMS (Y : α → ℝ) (a : α) (t : ℝ) :=
  Real.sqrt (∫ x, r.pull Y a (x,t)^2 ∂ρ)

omit [IsProbabilityMeasure μ] in
private theorem rms_integrable {a : α} (hy : MemLp (r.pull Y a) 2 (ρ.prod arc)) :
    Integrable (r.mehlerRMS Y a) arc := by
  have h := ((memLp_two_iff_integrable_sq hy.1).mp hy).integral_prod_right
  have hm : AEStronglyMeasurable (r.mehlerRMS Y a) arc :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable h.1)
  suffices he : MemLp (r.mehlerRMS Y a) 2 arc from he.integrable (by norm_num)
  apply (memLp_two_iff_integrable_sq hm).mpr
  exact h.congr (.of_forall fun _ => (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
private theorem rms_pair {f : X → ℝ} (hf : MemLp f 2 ρ) (v : L₀) :
    (∫ x, f x * W.evaluate v x ∂ρ) ≤ Real.sqrt (∫ x, f x^2 ∂ρ) * ‖v‖ := by
  have hw : MemLp (W.evaluate v) 2 ρ := by
    apply (memLp_two_iff_integrable_sq (W.measurable_evaluate v).aestronglyMeasurable).mpr
    simpa only [Nat.mul_one,sq_abs] using W.integrable_even_abs v 1
  have hnorm {g : X → ℝ} (hg : MemLp g 2 ρ) :
      ‖hg.toLp _‖ = Real.sqrt (∫ x, g x ^ 2 ∂ρ) := by
    conv => lhs;rw [←Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    simp [hx,pow_two]
  have hnoise : ‖hw.toLp _‖ = ‖v‖ := by
    rw [hnorm]
    simp_rw [pow_two]
    rw [W.integral_noise_product,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have he : (∫ x, f x * W.evaluate v x ∂ρ) = ⟪hf.toLp _, hw.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hw.coeFn_toLp] with x hx h'
    rw [hx,h',real_inner_comm]
    rfl
  rw [he,←hnorm hf,←hnoise]
  exact real_inner_le_norm _ _

omit [IsProbabilityMeasure μ] in
theorem mehler_pointwise {a : α} (hY : Measurable Y) (hy : MemLp (r.pull Y a) 2 (ρ.prod arc)) :
    ‖r.primitive (stamp W) Y a‖ ≤ ∫ t, r.mehlerRMS Y a t ∂arc := by
  let v := r.primitive (stamp W) Y a
  have hh : ‖v‖^2 = ∫ p, r.pull Y a p * W.evaluate v p.1 ∂ρ.prod arc := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(stamp W).adjoint (r.vector Y a),v⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,vector,dif_pos hy]
    apply integral_congr_ae
    filter_upwards [hy.coeFn_toLp,stamp_eval W v] with p hp hv
    rw [hp,hv,RCLike.inner_apply',RCLike.conj_to_real]
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · change ‖v‖ ≤ _
    rw [←hv]
    exact integral_nonneg (fun _ => Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_right _ hv
  change ‖v‖ * ‖v‖ ≤ _
  have hi : Integrable (fun p => r.pull Y a p * W.evaluate v p.1) (ρ.prod arc) :=
    hy.integrable_mul (copy_mem W v)
  rw [←sq,hh,integral_prod_symm _ hi,← integral_mul_const]
  refine integral_mono_ae hi.integral_prod_right ((r.rms_integrable hy).mul_const _) ?_
  filter_upwards [((memLp_two_iff_integrable_sq hy.1).mp hy).prod_left_ae] with t ht
  have he : Measurable (fun x => r.pull Y a (x,t)) :=
    (r.pull_meas hY).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact rms_pair W ((memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr ht) v

/-- The domination of the local primitive before changing the angle to OU time. -/
theorem T_OU_point (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    ∀ᵐ a ∂μ, Integrable (r.mehlerRMS Y a) arc ∧
      ‖r.primitive (stamp W) Y a‖ ≤ ∫ t in Set.Ioc 0 (Real.pi/2), r.mehlerRMS Y a t := by
  filter_upwards [r.section_mem hY hy] with a ha
  exact ⟨r.rms_integrable ha,r.mehler_pointwise W hY ha⟩

end Critical.Tangent.Turn
end
