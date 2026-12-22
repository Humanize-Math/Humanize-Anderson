import PaperAlignment.CommonPrescribedTruncated

noncomputable section
namespace Critical.Shield.Prescribed
open Filter MeasureTheory Set Topology Real
set_option maxHeartbeats 730000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

open private split_cost from PaperAlignment.CommonPrescribedTruncated

theorem moving_sequence_rate {f g : ℕ → Z → ℝ} {k D H : Z → ℝ} {A : Set Z} {K n c ε : ℝ} {u : ℕ → ℝ}
    (hA : MeasurableSet A) (hf : ∀ t, Integrable (f t) μ) (hg : ∀ t, Integrable (g t) μ)
    (hk : Integrable k μ) (hz : (∫ z, k z ∂μ) = 0)
    (hH : IntegrableOn H A μ)
    (hu : ∀ᶠ t in atTop, ∃ F : Z → ℝ,
      (∀ᵐ z ∂μ, |(f t z - g t z) / u t + k z| ≤ F z) ∧
      Integrable (fun z => F z ^ 2) μ ∧ (∫ z, F z ^ 2 ∂μ) ≤ exp (K*n))
    (hd : ∀ᵐ z ∂μ.restrict A, Tendsto (fun j => (f j z - g j z)/u j) atTop (𝓝 (D z)))
    (hgood : ∀ᵐ z ∂μ.restrict A, |D z + k z| ≤ H z)
    (hS : μ.real Aᶜ ≤ exp (-(K+2*c)*n)) (hε : 0 < ε) :
    ∀ᶠ j in atTop, dist (∫ z, f j z ∂μ) (∫ z, g j z ∂μ) / |u j| ≤
      (∫ z in A, H z ∂μ) + ε + exp (-c*n) := by
  let V (t : ℕ) z := (f t z - g t z) / u t + k z
  have hi (t : ℕ) : Integrable (V t) μ := (((hf t).sub (hg t)).div_const _).add hk
  let T := exp ((K+c)*n)/2
  have ht : 0 < T := by unfold T; positivity
  have he : Tendsto (fun t => ∫ z in A, min |V t z| T ∂μ) atTop
      (𝓝 (∫ z in A, min |D z + k z| T ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => T) ?_ ?_ (integrable_const _) ?_
    · exact .of_forall fun j => (Tangent.Shift.truncate (g := V j)
        (hi j).abs ht).integrableOn.aestronglyMeasurable
    · refine .of_forall fun j => .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) ht.le)]
      exact min_le_right _ _
    · exact hd.mono fun z h => (h.add_const (k z)).abs.min tendsto_const_nhds
  have hh' : (∫ z in A, min |D z + k z| T ∂μ) ≤ ∫ z in A, H z ∂μ :=
    integral_mono_of_nonneg (.of_forall fun _ => le_min (abs_nonneg _) ht.le) hH
      (hgood.mono fun _ h => (min_le_left _ _).trans h)
  filter_upwards [he.eventually (gt_mem_nhds (hh'.trans_lt (lt_add_of_pos_right _ hε))),hu]
    with t ht' hu'
  have he' : (∫ z, V t z ∂μ) = ((∫ z, f t z ∂μ) - (∫ z, g t z ∂μ))/u t := by
    have hu'' : Integrable (fun z => (f t z - g t z) / u t) μ := ((hf t).sub (hg t)).div_const _
    rw [show V t = (fun z => (f t z - g t z) / u t + k z) from rfl,integral_add hu'' hk,hz,
      add_zero,integral_div,integral_sub (hf _) (hg _)]
  rw [Real.dist_eq,← abs_div,← he']
  obtain ⟨F,hF,hj,hk'⟩ := hu'
  exact (split_cost hA (hi t) hF hj hk' hS).trans (add_le_add ht'.le le_rfl)

end Critical.Shield.Prescribed
