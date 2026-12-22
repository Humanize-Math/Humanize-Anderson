import PaperAlignment.CommonPrescribedException
import Critical.MeterWindow

/-! The majorant can depend on the increment. Its second moment is
controlled before the increment is sent to zero. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Filter MeasureTheory Set Topology Real
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

private theorem split_cost {K n c : ℝ} {F V : Z → ℝ} {A : Set Z}
    (hA : MeasurableSet A) (hi : Integrable V μ)
    (hu : ∀ᵐ z ∂μ, |V z| ≤ F z) (hj : Integrable (fun z => F z ^ 2) μ)
    (hF : (∫ z, F z ^ 2 ∂μ) ≤ exp (K*n))
    (hS : μ.real Aᶜ ≤ exp (-(K+2*c)*n)) :
    let T := exp ((K+c)*n)/2
    |∫ z, V z ∂μ| ≤ (∫ z in A, min |V z| T ∂μ) + exp (-c*n) := by
  intro T
  have ht : 0 < T := by unfold T; positivity
  have hp : 0 < 4*T := by positivity
  have ha := Tangent.Shift.truncate (g := V) hi.abs ht
  have hb : (∫ z in Aᶜ, min |V z| T ∂μ) ≤ exp (-c*n)/2 := by
    refine (integral_mono ha.integrableOn (integrable_const T)
      (fun z => min_le_right _ _)).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hS ht.le).trans_eq ?_
    unfold T
    rw [← mul_div_assoc,← exp_add]
    congr 2
    ring
  have hc : (∫ z, F z ^ 2 ∂μ) / (4*T) ≤ exp (-c*n)/2 := by
    rw [div_le_iff₀ hp]
    refine hF.trans_eq ?_
    unfold T
    rw [show exp (-c*n)/2 * (4*(exp ((K+c)*n)/2)) =
        exp (-c*n) * exp ((K+c)*n) by ring,← exp_add]
    congr 1
    ring
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs
    (ha.add (hj.div_const (4*T))) ?_).trans ?_)
  · filter_upwards [hu] with z h
    change |V z| ≤ min |V z| T + (F z)^2/(4*T)
    rcases le_total |V z| T with he|he
    · rw [min_eq_left he]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right he,← sub_le_iff_le_add',le_div_iff₀ hp]
    nlinarith only [sq_nonneg (|V z|-2*T),pow_le_pow_left₀ (abs_nonneg _) h 2]
  · simp only [Pi.add_apply,Pi.div_apply]
    rw [integral_add ha (hj.div_const (4*T)),integral_div,← integral_add_compl hA ha,add_assoc]
    exact add_le_add le_rfl ((add_le_add hb hc).trans_eq (add_halves _))

theorem sequence_rate {f : ℝ → Z → ℝ} {k D H : Z → ℝ} {A : Set Z} {K n c : ℝ}
    (hA : MeasurableSet A) (hf : ∀ t, Integrable (f t) μ)
    (hk : Integrable k μ) (hz : (∫ z, k z ∂μ) = 0)
    (hH : IntegrableOn H A μ)
    (hu : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∃ F : Z → ℝ,
      (∀ᵐ z ∂μ, |(f t z - f 0 z) / t + k z| ≤ F z) ∧
      Integrable (fun z => F z ^ 2) μ ∧ (∫ z, F z ^ 2 ∂μ) ≤ exp (K*n))
    (hd : ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[≠] (0:ℝ)) → ∀ᵐ z ∂μ.restrict A,
      Tendsto (fun j => (f (u j) z - f 0 z)/u j) atTop (𝓝 (D z)))
    (hgood : ∀ᵐ z ∂μ.restrict A, |D z + k z| ≤ H z)
    (hS : μ.real Aᶜ ≤ exp (-(K+2*c)*n)) :
    Filter.limsup (fun t => dist (∫ z, f t z ∂μ) (∫ z, f 0 z ∂μ) / |t|) (𝓝[≠] 0) ≤
      (∫ z in A, H z ∂μ) + exp (-c*n) := by
  let V (t : ℝ) z := (f t z - f 0 z) / t + k z
  have hi (t : ℝ) : Integrable (V t) μ := (((hf t).sub (hf 0)).div_const _).add hk
  let T := exp ((K+c)*n)/2
  have ht : 0 < T := by unfold T; positivity
  have he : Tendsto (fun t => ∫ z in A, min |V t z| T ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ z in A, min |D z + k z| T ∂μ)) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu'
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => T) ?_ ?_ (integrable_const _) ?_
    · exact .of_forall fun j => (Tangent.Shift.truncate (g := V (u j))
        (hi (u j)).abs ht).integrableOn.aestronglyMeasurable
    · refine .of_forall fun j => .of_forall fun z => ?_
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) ht.le)]
      exact min_le_right _ _
    · exact (hd u hu').mono fun z h => (h.add_const (k z)).abs.min tendsto_const_nhds
  have hh' : (∫ z in A, min |D z + k z| T ∂μ) ≤ ∫ z in A, H z ∂μ :=
    integral_mono_of_nonneg (.of_forall fun _ => le_min (abs_nonneg _) ht.le) hH
      (hgood.mono fun _ h => (min_le_left _ _).trans h)
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := exists_between hbad
  apply not_le_of_gt hr'
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le _ (fun _ => div_nonneg dist_nonneg (abs_nonneg _))) ?_
  have hd' := he.eventually (gt_mem_nhds (lt_sub_iff_add_lt.mpr
    ((add_le_add hh' le_rfl).trans_lt hr)))
  filter_upwards [hd',hu] with t ht' hu'
  have he' : (∫ z, V t z ∂μ) = ((∫ z, f t z ∂μ) - (∫ z, f 0 z ∂μ))/t := by
    have hu'' : Integrable (fun z => (f t z - f 0 z) / t) μ := ((hf t).sub (hf 0)).div_const _
    rw [show V t = (fun z => (f t z - f 0 z) / t + k z) from rfl,integral_add hu'' hk,hz,
      add_zero,integral_div,integral_sub (hf _) (hf _)]
  rw [Real.dist_eq,← abs_div,← he']
  obtain ⟨F,hF,hj,hk'⟩ := hu'
  exact (split_cost hA (hi t) hF hj hk' hS).trans
    ((add_le_add (le_of_lt ht') le_rfl).trans_eq (sub_add_cancel _ _))

#print axioms sequence_rate
end Critical.Shield.Prescribed
