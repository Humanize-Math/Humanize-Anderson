import FixedMass.RareBesselCompactGain

/-! Monotone truncation of the positive source extends the Bessel gain
from bounded compact supports to the actual mixed-source Lᵖ spaces. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal NNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rareBesselConvolution_measurable_of_measurable
    {f : Coordinates 4 → ℝ} (hf : Measurable f) : Measurable (rareBesselConvolution f) :=
  ((((measurable_rareBesselKernel.comp (measurable_fst.sub measurable_snd)).mul
    (hf.comp measurable_snd)) : Measurable (fun z : Coordinates 4 × Coordinates 4 =>
      rareBesselKernel (z.1-z.2)*f z.2)).stronglyMeasurable.integral_prod_right').measurable

theorem rare_positive_bessel_gain_of_Talenti
    (hSobolev : TalentiSharpSobolev4) {r s b : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2)
    (hs : s.HolderConjugate b) (hExp : (r-1)*b = 2*r) {f : Coordinates 4 → ℝ}
    (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hF : MemLp f (ENNReal.ofReal s) volume) :
    (∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*f y)) ∧
      eLpNorm (rareBesselConvolution f) (ENNReal.ofReal (2*r)) volume ≤
        ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm f (ENNReal.ofReal s) volume := by
  let t (n : ℕ) (x : Coordinates 4) := (closedBall (0 : Coordinates 4) n).indicator (fun z => min (f z) n) x
  let q := ENNReal.ofReal (2*r)
  let C := ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm f (ENNReal.ofReal s) volume
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_lt_top.ne
  let c : ℝ≥0 := C.toNNReal
  have hc : (c : ℝ≥0∞) = C := ENNReal.coe_toNNReal hC
  have htM (n : ℕ) : Measurable (t n) := (hf.min measurable_const).indicator isClosed_closedBall.measurableSet
  have ht₀ (n : ℕ) (x : Coordinates 4) : 0 ≤ t n x := by
    by_cases hx : x ∈ closedBall (0 : Coordinates 4) (n : ℝ)
    · simpa only [t,indicator_of_mem hx] using le_min (hf₀ x) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    · simp only [t,indicator_of_not_mem hx,le_refl]
  have htB (n : ℕ) (x : Coordinates 4) : t n x ≤ n := by
    by_cases hx : x ∈ closedBall (0 : Coordinates 4) (n : ℝ)
    · simpa only [t,indicator_of_mem hx] using (min_le_right (f x) (n : ℝ))
    · simpa only [t,indicator_of_not_mem hx] using (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have htF (n : ℕ) (x : Coordinates 4) : t n x ≤ f x := by
    by_cases hx : x ∈ closedBall (0 : Coordinates 4) (n : ℝ)
    · simpa only [t,indicator_of_mem hx] using (min_le_left (f x) (n : ℝ))
    · simpa only [t,indicator_of_not_mem hx] using hf₀ x
  have htL (n : ℕ) : MemLp (t n) (ENNReal.ofReal s) volume :=
    hF.mono' (htM n).aestronglyMeasurable (.of_forall fun x => (Real.norm_of_nonneg (ht₀ n x)).trans_le (htF n x))
  have htS (n : ℕ) (x : Coordinates 4) (hx : (n : ℝ) < ‖x‖) : t n x = 0 := by
    have hX : x ∉ closedBall (0 : Coordinates 4) (n : ℝ) := by
      simpa only [mem_closedBall,dist_zero_right,not_le] using hx
    simp only [t,indicator_of_not_mem hX]
  have hRows (n : ℕ) (x : Coordinates 4) : Integrable (fun y => rareBesselKernel (x-y)*t n y) :=
    rareBesselConvolution_integrable_row_of_bounded (htM n).aestronglyMeasurable
      (fun y => (Real.norm_of_nonneg (ht₀ n y)).trans_le (htB n y)) x
  have hFn (n : ℕ) : eLpNorm (rareBesselConvolution (t n)) q volume ≤ C := by
    refine (eLpNorm_rare_positive_bounded_compact_bessel hSobolev (htM n).aestronglyMeasurable
      ((htL n).locallyIntegrable (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hs.lt.le))
      (Nat.cast_nonneg _) (ht₀ n) (htB n) (htS n) hr hr₂ hs hExp (htL n)).trans ?_
    exact mul_le_mul_left' (eLpNorm_mono_ae_real (.of_forall fun x =>
      (Real.norm_of_nonneg (ht₀ n x)).trans_le (htF n x))) _
  have htMon (x : Coordinates 4) : Monotone (fun n => t n x) := by
    intro m n hmn
    change t m x ≤ t n x
    by_cases hx : x ∈ closedBall (0 : Coordinates 4) (m : ℝ)
    · have hnx : x ∈ closedBall (0 : Coordinates 4) (n : ℝ) :=
        closedBall_subset_closedBall (by exact_mod_cast hmn) hx
      simpa only [t,indicator_of_mem hx,indicator_of_mem hnx] using
        (min_le_min (le_refl (f x)) (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn))
    · rw [show t m x = 0 by simp only [t,indicator_of_not_mem hx]]
      exact ht₀ n x
  have htEventually (y : Coordinates 4) : (fun n => t n y) =ᶠ[atTop] fun _ => f y := by
    obtain ⟨N,hN⟩ := exists_nat_ge (max ‖y‖ (f y))
    refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
    have hYn : ‖y‖ ≤ (n : ℝ) := (le_max_left _ _).trans (hN.trans (by exact_mod_cast hn))
    have hFn : f y ≤ (n : ℝ) := (le_max_right _ _).trans (hN.trans (by exact_mod_cast hn))
    have hBall : y ∈ closedBall (0 : Coordinates 4) (n : ℝ) := by
      simpa only [mem_closedBall,dist_zero_right] using hYn
    simp only [t,indicator_of_mem hBall,min_eq_left hFn]
  let Q (x : Coordinates 4) := ∫⁻ y,ENNReal.ofReal (rareBesselKernel (x-y)*f y)
  have hConvergence (x : Coordinates 4) :
      Tendsto (fun n => ENNReal.ofReal (rareBesselConvolution (t n) x)) atTop (𝓝 (Q x)) := by
    let K (n : ℕ) (y : Coordinates 4) := ENNReal.ofReal (rareBesselKernel (x-y)*t n y)
    have hMon (y : Coordinates 4) : Monotone (fun n => K n y) :=
      fun n m hnm => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (htMon y hnm) (rareBesselKernel_nonneg _))
    have hK (n : ℕ) : Measurable (K n) :=
      ((measurable_rareBesselKernel.comp (measurable_const.sub measurable_id)).mul (htM n)).ennreal_ofReal
    have hSup (y : Coordinates 4) : (⨆ n, K n y) = ENNReal.ofReal (rareBesselKernel (x-y)*f y) := by
      apply tendsto_nhds_unique (tendsto_atTop_iSup (hMon y))
      exact tendsto_const_nhds.congr' ((htEventually y).mono fun n hn =>
        congrArg (fun z : ℝ => ENNReal.ofReal (rareBesselKernel (x-y)*z)) hn.symm)
    have hInt n : ENNReal.ofReal (rareBesselConvolution (t n) x) = ∫⁻ y, K n y :=
      ofReal_integral_eq_lintegral_ofReal (hRows n x)
        (.of_forall fun y => mul_nonneg (rareBesselKernel_nonneg _) (ht₀ n y))
    simp_rw [hInt,show Q x = (∫⁻ y,⨆ n, K n y) by simp_rw [hSup]; rfl]
    rw [lintegral_iSup hK (fun n m hnm y => hMon y hnm)]
    exact tendsto_atTop_iSup (fun n m hnm => lintegral_mono (fun y => hMon y hnm))
  have hq₀ : q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hFinite : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Q x < ⊤ := by
    have hL := ae_bdd_liminf_atTop_of_eLpNorm_bdd (R := c) hq₀
      (fun n => rareBesselConvolution_measurable_of_measurable (htM n))
      (fun n => (hFn n).trans_eq hc.symm)
    filter_upwards [hL] with x hx
    have hEq (n : ℕ) : ‖rareBesselConvolution (t n) x‖ₑ =
        ENNReal.ofReal (rareBesselConvolution (t n) x) := by
      rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg (rareBesselConvolution_nonneg (ht₀ n) x)]
    simp_rw [hEq] at hx
    rwa [(hConvergence x).liminf_eq] at hx
  have hRow (x : Coordinates 4) (hx : Q x < ⊤) :
      Integrable (fun y => rareBesselKernel (x-y)*f y) := by
    refine ⟨((measurable_rareBesselKernel.comp (measurable_const.sub measurable_id)).mul hf).aestronglyMeasurable,?_⟩
    change (∫⁻ y,‖rareBesselKernel (x-y)*f y‖ₑ) < ⊤
    simp_rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg (mul_nonneg (rareBesselKernel_nonneg _) (hf₀ _))]
    exact hx
  refine ⟨hFinite.mono hRow,?_⟩
  have hAe : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), Tendsto (fun n => rareBesselConvolution (t n) x)
      atTop (𝓝 (rareBesselConvolution f x)) := hFinite.mono fun x hx => by
    have hLimit : ENNReal.ofReal (rareBesselConvolution f x) = Q x :=
      ofReal_integral_eq_lintegral_ofReal (hRow x hx)
        (.of_forall fun y => mul_nonneg (rareBesselKernel_nonneg _) (hf₀ y))
    have ht := (ENNReal.continuousAt_toReal hx.ne).tendsto.comp (hConvergence x)
    rw [← hLimit] at ht
    simpa only [Function.comp_def,ENNReal.toReal_ofReal (rareBesselConvolution_nonneg hf₀ x),
      ENNReal.toReal_ofReal (rareBesselConvolution_nonneg (ht₀ _) _)] using ht
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q)
    (fun n => (rareBesselConvolution_measurable_of_measurable (htM n)).aestronglyMeasurable)
    (rareBesselConvolution f) hAe).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall hFn)

theorem rare_bessel_gain_of_Talenti
    (hSobolev : TalentiSharpSobolev4) {r s b : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2)
    (hs : s.HolderConjugate b) (hExp : (r-1)*b = 2*r) {f : Coordinates 4 → ℝ}
    (hf : MemLp f (ENNReal.ofReal s) volume) :
    (∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*f y)) ∧
      MemLp (rareBesselConvolution f) (ENNReal.ofReal (2*r)) volume ∧
      eLpNorm (rareBesselConvolution f) (ENNReal.ofReal (2*r)) volume ≤
        ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm f (ENNReal.ofReal s) volume := by
  let F := hf.aestronglyMeasurable.mk f
  have hF : Measurable F := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hEq := hf.aestronglyMeasurable.ae_eq_mk
  have hLp := hf.ae_eq hEq
  let G (x : Coordinates 4) := ‖F x‖
  have ⟨hRows,hBound⟩ := rare_positive_bessel_gain_of_Talenti hSobolev hr hr₂ hs hExp
    hF.norm (fun x => norm_nonneg (F x)) hLp.norm
  have hRow (x : Coordinates 4) (hx : Integrable (fun y => rareBesselKernel (x-y)*G y)) :
      Integrable (fun y => rareBesselKernel (x-y)*F y) := by
    have hM : Measurable (fun y => rareBesselKernel (x-y)*F y) :=
      (measurable_rareBesselKernel.comp (measurable_const.sub measurable_id)).mul hF
    refine hx.mono' hM.aestronglyMeasurable (.of_forall fun y => ?_)
    change ‖rareBesselKernel (x-y)*F y‖ ≤ rareBesselKernel (x-y)*‖F y‖
    rw [norm_mul,Real.norm_of_nonneg (rareBesselKernel_nonneg _)]
  have hPoint : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), ‖rareBesselConvolution F x‖ ≤ rareBesselConvolution G x :=
    .of_forall fun x => by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      exact .of_forall fun y => by
        change ‖rareBesselKernel (x-y)*F y‖ = rareBesselKernel (x-y)*‖F y‖
        rw [norm_mul,Real.norm_of_nonneg (rareBesselKernel_nonneg _)]
  have hOut : eLpNorm (rareBesselConvolution F) (ENNReal.ofReal (2*r)) volume ≤
      ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm f (ENNReal.ofReal s) volume := by
    refine (eLpNorm_mono_ae_real hPoint).trans (hBound.trans_eq ?_)
    change ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm (fun x => ‖F x‖) (ENNReal.ofReal s) volume =
      ENNReal.ofReal (rareBesselGainConstant r)*eLpNorm f (ENNReal.ofReal s) volume
    rw [eLpNorm_norm,eLpNorm_congr_ae hEq]
  refine ⟨hRows.mono (fun x hx => (hRow x hx).congr
    (hEq.mono fun y hy => congrArg (rareBesselKernel (x-y) * ·) hy.symm)),?_⟩
  rw [rareBesselConvolution_congr hEq]
  exact ⟨⟨(rareBesselConvolution_measurable_of_measurable hF).aestronglyMeasurable,
    hOut.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩,hOut⟩

end FixedMass
