import FixedMass.RegionalProductAverage

/-! A uniform conditional comparison survives integration over the
same deterministic time interval. -/

open Filter Function MeasureTheory Set

noncomputable section
namespace FixedMass

theorem ae_abs_timeIntegral_sub_regionalProductAverage_le
    {T A B : Type*} [MeasurableSpace T] [MeasurableSpace A] [MeasurableSpace B]
    {σ : Measure T} [IsFiniteMeasure σ] {μ : Measure A} [SFinite μ]
    {ν : Measure B} [IsProbabilityMeasure ν]
    (F : (A × B) × T → ℝ) (hF : Measurable F) (hInt : Integrable F ((μ.prod ν).prod σ))
    {d : ℝ} (hOsc : ∀ᵐ t ∂σ, ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ∀ᵐ y' ∂ν, |F ((x,y),t)-F ((x,y'),t)| ≤ d) :
    let G (p : A × B) := ∫ t, F (p,t) ∂σ
    ∀ᵐ p ∂μ.prod ν, |G p-regionalProductAverage ν G p.1| ≤ d*σ.real univ := by
  intro G
  let Ω := A × (B × B)
  let L (w : Ω × T) : (A × B) × T := ((w.1.1,w.1.2.1),w.2)
  let R (w : Ω × T) : (A × B) × T := ((w.1.1,w.1.2.2),w.2)
  have hL : Measurable L :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd
  have hR : Measurable R :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
      measurable_snd
  let P (p : Ω × T) : Prop := |F (L p)-F (R p)| ≤ d
  have hP : MeasurableSet {p | P p} := by
    simpa only [Real.norm_eq_abs] using measurableSet_le
      ((hF.comp hL).sub (hF.comp hR)).norm (measurable_const (a := d))
  have hPS : MeasurableSet {p : T × Ω | P p.swap} := hP.preimage measurable_swap
  have hEvent' : ∀ᵐ p : T × Ω ∂σ.prod (μ.prod (ν.prod ν)), P p.swap := by
    apply (Measure.ae_prod_iff_ae_ae hPS).2
    filter_upwards [hOsc] with t ht
    let P₀ (p : Ω) : Prop := P (p,t)
    have hP₀ : MeasurableSet {p | P₀ p} := hP.preimage (measurable_id.prodMk measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hP₀).2
    filter_upwards [ht] with x hx
    let P₁ (p : B × B) : Prop := P₀ (x,p)
    have hP₁ : MeasurableSet {p | P₁ p} := hP₀.preimage (measurable_const.prodMk measurable_id)
    exact (Measure.ae_prod_iff_ae_ae hP₁).2 hx
  have hEvent : ∀ᵐ p ∂(μ.prod (ν.prod ν)).prod σ, P p := by
    have h : ∀ᵐ p ∂(σ.prod (μ.prod (ν.prod ν))).map Prod.swap, P p :=
      (ae_map_iff measurable_swap.aemeasurable hP).2 hEvent'
    rwa [Measure.prod_swap] at h
  have hSlices := Measure.ae_ae_of_ae_prod hEvent
  have hI := Measure.ae_ae_of_ae_prod (μ := μ) (ν := ν) hInt.prod_right_ae
  have hIntG : Integrable G (μ.prod ν) := hInt.integral_prod_left
  have hMeasG : Measurable G := hF.stronglyMeasurable.integral_prod_right'.measurable
  apply ae_abs_sub_regionalProductAverage_le G hMeasG hIntG
  filter_upwards [hI,Measure.ae_ae_of_ae_prod hSlices] with x hx hx'
  filter_upwards [hx,Measure.ae_ae_of_ae_prod hx'] with y hy hy'
  filter_upwards [hx,hy'] with y' hyInt hTime
  change |(∫ t, F ((x,y),t) ∂σ)-(∫ t, F ((x,y'),t) ∂σ)| ≤ _
  rw [← integral_sub hy hyInt,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const
    (by simpa only [P,L,R,Real.norm_eq_abs] using hTime)

end FixedMass
