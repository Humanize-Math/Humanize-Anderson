import PaperAlignment.PowerLensMixture
noncomputable section
namespace Critical.Tangent.FreeSum.Probe
open PAM4D FixedMass MeasureTheory RealAxis Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensMixtureLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
set_option maxRecDepth 3500
set_option Elab.async false

open Metric
open Even
local notation "PT" => UnitTorus × UnitTorus


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  {t δ r a B C : ℝ} (ht : 0 < t) (hδ : 0 < δ)
  {T : Ω → UnitTorusOperator}

include ht in
theorem gap (hu : δ < 1/100) : 0 < t/16-δ*t := by
  nlinarith only [ht,mul_lt_mul_of_pos_right hu ht]

theorem smear (hu : δ < 1/100) (V : UnitTorusOperator) (p : PT) :
    Reading.report ht V p =
      ∫ q, Reading.shortReport ht hδ V q ∂pair (t/16-δ*t) p := by
  have he := physicalHeatSmoothedKernel_congr_time
    (by positivity : 0 < t/16) (add_pos (gap ht hu) (mul_pos hδ ht))
    (by ring) V p.1 p.2
  rcases p with ⟨x,y⟩
  unfold Reading.report Reading.shortReport
  rw [integral_const_mul,he,physicalHeatSmoothedKernel_integral_probeMeasure (gap ht hu)]
  rfl

theorem joint (hT : AEStronglyMeasurable T μ)
    (ρ : Measure (PT)) [IsProbabilityMeasure ρ] :
    AEStronglyMeasurable (Function.uncurry (fun q z => Reading.shortReport ht hδ (T z) q))
      (ρ.prod μ) := by
  let w := physicalHeatVector (L:=1) (mul_pos hδ ht)
  let V := fun p : (PT) × Ω => T p.2
  have hw : Continuous w := continuous_physicalHeatVector _
  have hx : AEStronglyMeasurable (fun z : (PT) × Ω => w z.1.1) (ρ.prod μ) :=
    hw.comp_aestronglyMeasurable (measurable_fst.comp measurable_fst).aestronglyMeasurable
  have hy : AEStronglyMeasurable (fun z : (PT) × Ω => w z.1.2) (ρ.prod μ) :=
    hw.comp_aestronglyMeasurable (measurable_snd.comp measurable_fst).aestronglyMeasurable
  have hv : AEStronglyMeasurable V (ρ.prod μ) := hT.snd
  have ha : Continuous (fun p : UnitTorusOperator × UnitTorusL2 => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hb : AEStronglyMeasurable (fun z : (PT) × Ω => V z (w z.1.2)) (ρ.prod μ) :=
    ha.comp_aestronglyMeasurable (hv.prodMk hy)
  change AEStronglyMeasurable (fun z : (PT) × Ω =>
    ((t^3:ℝ):ℂ)*⟪w z.1.1,V z (w z.1.2)⟫_ℂ) (ρ.prod μ)
  exact aestronglyMeasurable_const.mul (hx.inner hb)

theorem monotone (hu : δ < 1/100) (hT : AEStronglyMeasurable T μ) (p : PT)
    (hy : ∀ q : PT, Bound μ 128 (fun z => Reading.shortReport ht hδ (T z) q) B) :
    Bound μ 128 (fun z => Reading.report ht (T z) p) B := by
  let ρ := pair (t/16-δ*t) p
  letI : IsProbabilityMeasure ρ := prob (gap ht hu) p
  simp_rw [smear ht hδ hu _ p]
  exact mix (F:=fun q z => Reading.shortReport ht hδ (T z) q)
    (joint ht hδ hT ρ) (hy p).pos (.of_forall hy)

theorem localized (hu : δ < 1/100) (hT : AEStronglyMeasurable T μ)
    (hr : 0 < r) (htime : t = r^2) (ha : 1 ≤ a) (p : PT)
    (hy : ∀ q : PT, dist p q < a*r/8 →
      Bound μ 128 (fun z => Reading.shortReport ht hδ (T z) q) B)
    (hx : ∀ q : PT, Bound μ 128 (fun z => Reading.shortReport ht hδ (T z) q) C) :
    Bound μ 128 (fun z => Reading.report ht (T z) p)
      (B + 8*Real.exp (-a/64)*C) := by
  let ρ := pair (t/16-δ*t) p
  let U := {q : PT | dist p q < a*r/8}
  letI : IsProbabilityMeasure ρ := prob (gap ht hu) p
  have hU : MeasurableSet U :=
    measurableSet_lt (measurable_const.dist measurable_id) measurable_const
  have hi (z : Ω) : Integrable (fun q => Reading.shortReport ht hδ (T z) q) ρ := by
    have hc : Continuous (fun q => Reading.shortReport ht hδ (T z) q) :=
      continuous_const.mul (continuous_physicalHeatSmoothedKernel _ _)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ρ.real Uᶜ ≤ 8*Real.exp (-a/64) := by
    have hh : Uᶜ = {q : PT | a*r/8 ≤ dist p q} := by ext; simp [U]
    rw [hh]
    exact tail (gap ht hu) hr ha ((sub_le_self _ (mul_pos hδ ht).le).trans_eq (by rw [htime])) p
  have h₀ : 0 ≤ B := (hy p (by rw [dist_self];have := zero_lt_one.trans_le ha;positivity)).pos
  simp_rw [smear ht hδ hu _ p]
  exact (mix_split (F:=fun q z => Reading.shortReport ht hδ (T z) q)
    (fun ρ _ => joint ht hδ hT ρ) hi h₀ (hx p).pos hU hy hx).mono
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (hx p).pos))

end Critical.Tangent.FreeSum.Probe
end
