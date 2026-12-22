import Critical.TransitArcRightMoment
import Critical.TransitArcFirstError

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge
open Filter MeasureTheory Set Topology
open scoped ENNReal
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N C : ℝ} {F : ℕ → Ω → ℝ} {Y : Ω → ℝ}

/-- The constants minimizing the centered error may change with the
difference quotient. A subsequence with convergent centers suffices. -/
theorem firstSpread.limit (h : ∀ n, firstSpread μ (F n) C N)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (Y z))) :
    firstSpread μ Y C N := by
  choose c hi hb using h
  have hc : ∃ K : ℝ, ∃ᶠ n in atTop, c n ∈ Icc (-K) K := by
    by_contra! hh
    have hu : (fun _ : Ω => (∞ : ℝ≥0∞)) =ᵐ[μ]
        fun z => liminf (fun n => ENNReal.ofReal ((F n z-c n)^2)) atTop := by
      filter_upwards [ht] with z hz
      have ha : Tendsto (fun n => |F n z-c n|) atTop atTop := by
        refine tendsto_atTop.2 fun K => ?_
        filter_upwards [not_frequently.mp (hh (K+(|Y z|+1))),hz.abs.eventually (gt_mem_nhds (lt_add_one _))]
          with n hn hn'
        have hd : K+(|Y z|+1) < |c n| := lt_of_not_ge (fun he => hn (abs_le.mp he))
        linarith only [hd,hn',abs_sub_abs_le_abs_sub (c n) (F n z),abs_sub_comm (c n) (F n z)]
      have hs := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp ha
      simpa only [Function.comp_def,sq_abs] using
        (ENNReal.tendsto_ofReal_atTop.comp hs).liminf_eq.symm
    have ha : (∫⁻ _ : Ω, (∞ : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal ((C/N)^2/4) := by
      rw [lintegral_congr_ae hu]
      refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
      rw [liminf_eq_iSup_iInf_of_nat]
      refine iSup_le fun n => iInf₂_le_of_le n le_rfl ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hb n)
    simp at ha
  obtain ⟨K,hK⟩ := hc
  obtain ⟨a,_,φ,hφ,h₁⟩ := isCompact_Icc.isSeqCompact.subseq_of_frequently_in hK
  refine ⟨a,Critical.Tangent.second_of_ae_limit
    (U:=fun n z => F (φ n) z-c (φ n)) (fun n => hi (φ n)) ?_ (fun n => hb (φ n))⟩
  filter_upwards [ht] with z hz
  exact (hz.comp hφ.tendsto_atTop).sub h₁

end Critical.Shield.Method.Vary.Gauge
