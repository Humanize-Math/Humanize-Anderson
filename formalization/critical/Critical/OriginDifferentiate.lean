import Critical.PivotLimit

/-! Differentiation of a quadratic expectation when only the second
moments of the field secants are bounded. The dominating functions
may depend on a small parameter, and no path supremum is needed. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter MeasureTheory Set Topology
open scoped ENNReal
set_option maxHeartbeats 320000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f u : ℕ → Ω → ℝ} {d v : Ω → ℝ} {C a : ℝ}

private theorem lower_envelope {b : ℕ → ℝ} (hi : ∀ n, Integrable (f n) μ)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (d z)))
    (hb : ∀ᶠ n in atTop, (∀ z, 0 ≤ f n z) ∧ (∫ z, f n z ∂μ) ≤ b n)
    (hc : Tendsto b atTop (𝓝 a)) :
    Integrable d μ ∧ (∫ z, d z ∂μ) ≤ a := by
  have hd : 0 ≤ a := ge_of_tendsto hc (hb.mono fun _ h => (integral_nonneg h.1).trans h.2)
  have he : ∀ᵐ z ∂μ, 0 ≤ d z :=
    ht.mono fun z hz => ge_of_tendsto hz (hb.mono fun _ h => h.1 z)
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ht
  have hu : (∫⁻ z, ENNReal.ofReal (d z) ∂μ) ≤ ENNReal.ofReal a := by
    have hh : (fun z => ENNReal.ofReal (d z)) =ᵐ[μ]
        (fun z => liminf (fun n => ENNReal.ofReal (f n z)) atTop) :=
      ht.mono fun _ hz => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq.symm
    rw [lintegral_congr_ae hh]
    refine (lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans
      ((liminf_le_liminf ?_).trans_eq
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc).liminf_eq)
    filter_upwards [hb] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall hn.1)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have hz : Integrable d μ :=
    ⟨hm,(hasFiniteIntegral_iff_ofReal he).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hz,(ENNReal.ofReal_le_ofReal_iff hd).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hz he]
  exact hu

private theorem upper_step (hi : ∀ n, Integrable (f n) μ)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (d z)))
    (ha : Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 a))
    (hu : ∀ n, Integrable (fun z => u n z ^ 2) μ)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hc : ∀ n, (∫ z, u n z ^ 2 ∂μ) ≤ C)
    (h : ∀ t : ℝ, 0 < t → ∃ W : Ω → ℝ, Integrable W μ ∧
       ∀ᶠ n in atTop, ∀ z, |f n z| ≤ W z + t * u n z ^ 2) :
    Integrable d μ ∧ (∫ z, d z ∂μ) ≤ a := by
  have hv := finite_square hu hc hl
  have hh (t : ℝ) (hp : 0 < t) : Integrable d μ ∧ (∫ z, d z ∂μ) ≤ a + t*C := by
    obtain ⟨W,hw,hh⟩ := h t hp
    let F n z := W z + t * u n z ^ 2 + f n z
    let D z := W z + t * v z ^ 2 + d z
    have hh' (n) : Integrable (F n) μ := (hw.add ((hu n).const_mul t)).add (hi n)
    have ht' : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (D z)) := by
      filter_upwards [hl,ht] with z hz hy
      exact (tendsto_const_nhds.add ((hz.pow 2).const_mul t)).add hy
    have hb : ∀ᶠ n in atTop, (∀ z, 0 ≤ F n z) ∧
        (∫ z, F n z ∂μ) ≤ (∫ z, W z ∂μ) + t*C + (∫ z, f n z ∂μ) := by
      filter_upwards [hh] with n hn
      constructor
      · intro z
        unfold F
        linarith only [(abs_le.mp (hn z)).1]
      unfold F
      rw [integral_add (show Integrable (fun z => W z + t * u n z ^ 2) μ from hw.add ((hu n).const_mul t)) (hi n),
        integral_add hw ((hu n).const_mul t),integral_const_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc n) hp.le)) le_rfl
    obtain ⟨hd,hb'⟩ := lower_envelope hh' ht' hb (tendsto_const_nhds.add ha)
    have hs : Integrable (fun z => W z + t * v z ^ 2) μ := hw.add (hv.const_mul t)
    have hD : Integrable d μ := by
      refine (hd.sub hs).congr (.of_forall fun z => ?_)
      exact add_sub_cancel_left _ _
    unfold D at hb'
    rw [integral_add hs hD,integral_add hw (hv.const_mul t),integral_const_mul] at hb'
    exact ⟨hD,by linarith only [hb',mul_nonneg hp.le (integral_nonneg (μ := μ) fun z => sq_nonneg (v z))]⟩
  refine ⟨(hh 1 zero_lt_one).1,?_⟩
  have he : Tendsto (fun t : ℝ => a+t*C) (𝓝[>] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const C)
  refine ge_of_tendsto he ?_
  filter_upwards [self_mem_nhdsWithin] with t hp
  exact (hh _ hp).2

theorem exchange (hi : ∀ n, Integrable (f n) μ)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 (d z)))
    (ha : Tendsto (fun n => ∫ z, f n z ∂μ) atTop (𝓝 a))
    (hu : ∀ n, Integrable (fun z => u n z ^ 2) μ)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hc : ∀ n, (∫ z, u n z ^ 2 ∂μ) ≤ C)
    (h : ∀ t : ℝ, 0 < t → ∃ W : Ω → ℝ, Integrable W μ ∧
       ∀ᶠ n in atTop, ∀ z, |f n z| ≤ W z + t * u n z ^ 2) :
    Integrable d μ ∧ (∫ z, d z ∂μ) = a := by
  obtain ⟨hd,hh⟩ := upper_step hi ht ha hu hl hc h
  have h' : Tendsto (fun n => ∫ z, -f n z ∂μ) atTop (𝓝 (-a)) := by
    simp_rw [integral_neg]
    exact ha.neg
  have hy : ∀ᵐ z ∂μ, Tendsto (fun n => -f n z) atTop (𝓝 (-d z)) :=
    ht.mono fun _ hz => hz.neg
  have hx := upper_step (f := fun n z => -f n z) (fun n => (hi n).neg) hy h' hu hl hc (by simpa only [abs_neg] using h)
  rw [integral_neg] at hx
  exact ⟨hd,le_antisymm hh (neg_le_neg_iff.mp hx.2)⟩

end Critical.Tangent.Origin
