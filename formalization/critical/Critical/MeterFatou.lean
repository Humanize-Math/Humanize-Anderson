import Critical.MeterDirections

/-! The derivative on a good event inherits the second-moment bound
of the signed secants, with no regularity assumption on the remaining
samples. -/
noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory Set Topology
open scoped ENNReal
set_option maxHeartbeats 450000
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x v : E} {f : E → Ω → ℝ} {M T : ℝ}


namespace SquareSecants

private theorem second_limit {μ : Measure Ω} {U : ℕ → Ω → ℝ}
    {V : Ω → ℝ} (hi : ∀ n, Integrable (fun z => U n z ^ 2) μ)
    (hs : ∀ᵐ z ∂μ, Tendsto (fun n => U n z) atTop (𝓝 (V z)))
    (hb : ∀ n, (∫ z, U n z ^ 2 ∂μ) ≤ M) :
    Integrable (fun z => V z ^ 2) μ ∧ (∫ z, V z ^ 2 ∂μ) ≤ M := by
  have hd : 0 ≤ M := (integral_nonneg (fun _ => sq_nonneg _)).trans (hb 0)
  have ht : ∀ᵐ z ∂μ, Tendsto (fun n => U n z^2) atTop (𝓝 (V z^2)) :=
    hs.mono fun _ hz => hz.pow 2
  have hm : AEStronglyMeasurable (fun z => V z^2) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht
  have hu : (∫⁻ z, ENNReal.ofReal (V z^2) ∂μ) ≤ ENNReal.ofReal M := by
    have he : (fun z => ENNReal.ofReal (V z^2)) =ᵐ[μ]
        (fun z => liminf (fun n => ENNReal.ofReal (U n z^2)) atTop) :=
      ht.mono fun _ hz => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_
    rw [liminf_eq_iSup_iInf_of_nat]
    refine iSup_le fun n => iInf₂_le_of_le n le_rfl ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hz : Integrable (fun z => V z^2) μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
      (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz (.of_forall fun _ => sq_nonneg _)]
  exact hu

theorem slope {S : Set Ω} {d : Ω → ℝ}
    (h : SquareSecants μ f x v M)
    (hr : ∀ p : ℕ → E × ℝ, Tendsto p atTop (offsets x) →
      ∀ᵐ z ∂μ.restrict S, Tendsto (fun n => change f v (p n) z) atTop (𝓝 (d z))) :
    IntegrableOn d S μ ∧ IntegrableOn (fun z => d z^2) S μ ∧ (∫ z in S, d z^2 ∂μ) ≤ M := by
  let p (n : ℕ) := (x,1/((n:ℝ)+1))
  have hp : Tendsto p atTop (offsets x) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 1/((n:ℝ)+1) ≠ 0; positivity)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.eventually h.bound)
  let a := fun n => p (n+N)
  let Y := fun n => change f v (a n)
  have hi (n : ℕ) : Integrable (fun z => Y n z^2) μ := (hN _ (Nat.le_add_left N n)).1
  have hb (n : ℕ) : (∫ z in S, Y n z^2 ∂μ) ≤ M :=
    (integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _) (hi n)).trans
      (hN _ (Nat.le_add_left N n)).2
  have hs := hr a (hp.comp (tendsto_add_atTop_nat N))
  obtain ⟨hg,hg'⟩ := second_limit (fun n => (hi n).integrableOn (s := S)) hs hb
  refine ⟨?_,hg,hg'⟩
  have hm : AEStronglyMeasurable d (μ.restrict S) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) hs
    exact (((h.integrable ((a n).1+(a n).2 • v)).sub (h.integrable (a n).1)).div_const
      (a n).2).integrableOn.aestronglyMeasurable
  refine (hg.add (integrable_const 1)).mono' hm (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  change |d z| ≤ d z^2+1
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (d z+1/2)],
    by nlinarith only [sq_nonneg (d z-1/2)]⟩

end SquareSecants
end Critical.Tangent
