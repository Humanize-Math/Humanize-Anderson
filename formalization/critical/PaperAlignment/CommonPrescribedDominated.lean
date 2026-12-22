import Critical.TangentWindow

/-! The derivative of the formal motion is used on the good set.
Compensation has zero average on the full sample space. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Filter MeasureTheory Set Topology
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}

theorem point_rate {f : ℝ → Z → ℝ} {M k D H : Z → ℝ} {A : Set Z}
    (hA : MeasurableSet A) (hf : ∀ t, Integrable (f t) μ)
    (hk : Integrable k μ) (hz : (∫ z, k z ∂μ) = 0)
    (hM : Integrable M μ) (hH : IntegrableOn H A μ)
    (hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, |(f t z - f 0 z) / t| ≤ M z)
    (hd : ∀ᵐ z ∂μ.restrict A, HasDerivAt (fun t => f t z) (D z) 0)
    (hgood : ∀ᵐ z ∂μ.restrict A, |D z + k z| ≤ H z) :
    Filter.limsup (fun t => dist (∫ z, f t z ∂μ) (∫ z, f 0 z ∂μ) / |t|) (𝓝[≠] 0) ≤
      (∫ z in A, H z ∂μ) + ∫ z in Aᶜ, M z + |k z| ∂μ := by
  let V (t : ℝ) z := (f t z - f 0 z) / t + k z
  have hi (t : ℝ) : Integrable (V t) μ := (((hf t).sub (hf 0)).div_const _).add hk
  let b z := M z + |k z|
  have hb : Integrable b μ := hM.add hk.abs
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂μ, |V t z| ≤ b z := by
    filter_upwards [hu] with t ht
    filter_upwards [ht] with z h
    exact (abs_add_le _ _).trans (add_le_add h le_rfl)
  have he : Tendsto (fun t => ∫ z in A, |V t z| ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ z in A, |D z + k z| ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hb.integrableOn ?_
    · exact .of_forall fun t => ((hi t).abs.integrableOn).aestronglyMeasurable
    · filter_upwards [hh] with t ht
      filter_upwards [ae_restrict_of_ae ht] with z h
      rw [Real.norm_eq_abs,abs_abs]
      exact h
    · filter_upwards [hd] with z h
      simpa only [slope_def_field,sub_zero,V] using
        ((hasDerivAt_iff_tendsto_slope.mp h).add_const (k z)).abs
  have hh' : (∫ z in A, |D z + k z| ∂μ) ≤ ∫ z in A, H z ∂μ :=
    integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hH hgood
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := exists_between hbad
  apply not_le_of_gt hr'
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le _ (fun _ => div_nonneg dist_nonneg (abs_nonneg _))) ?_
  have hd' := he.eventually (gt_mem_nhds (lt_sub_iff_add_lt.mpr
    ((add_le_add hh' le_rfl).trans_lt hr)))
  filter_upwards [hd',hh] with t ht hu'
  have he' : (∫ z, V t z ∂μ) = ((∫ z, f t z ∂μ) - (∫ z, f 0 z ∂μ))/t := by
    have hu'' : Integrable (fun z => (f t z - f 0 z) / t) μ := ((hf t).sub (hf 0)).div_const _
    rw [show V t = (fun z => (f t z - f 0 z) / t + k z) from rfl,integral_add hu'' hk,hz,
      add_zero,integral_div,integral_sub (hf _) (hf _)]
  rw [Real.dist_eq,← abs_div,← he']
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_add_compl hA (hi t).abs]
  have hc := integral_mono_ae ((hi t).abs.integrableOn (s := Aᶜ))
    hb.integrableOn (ae_restrict_of_ae hu')
  exact (add_le_add (le_of_lt ht) hc).trans_eq (sub_add_cancel _ _)

#print axioms point_rate
end Critical.Shield.Prescribed
