import PAM4D.TaggedThirdPrincipalDuhamel
import PAM4D.WilsonProjectedNormContinuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Fixed-target Duhamel integrability from bounded physical coefficient derivatives. -/

open Function MeasureTheory Set
open scoped ContinuousMap Interval

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)

theorem compactRelativeMeasureSmoothing4_continuous_constant {s : ℝ} (hs : 0 < s) {n : ℕ}
    (μ : Measure (Fin n → T)) [IsFiniteMeasure μ] :
    Continuous (compactRelativeMeasureSmoothing4 L s μ (fun _ => 1)) := by
  let Z₀ := Fin n → T
  let K (z : Z₀×Z₀) := (compactDiagonalProfile4 L s (z.1-z.2):ℂ)
  have hK : Continuous K := (Complex.continuous_ofReal.comp (wilsonCompactDiagonalProfile4_continuous hs)).comp
    (continuous_fst.sub continuous_snd)
  change Continuous (fun z : Z₀ => ∫ y, (compactDiagonalProfile4 L s (z-y):ℂ)*1 ∂μ)
  simp only [mul_one]
  simpa only [K,Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) (f := fun z y => K (z,y)) hK isCompact_univ)

theorem taggedFreeThirdPlacement4_fixed_derivative_integrable {ε δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (ht : 0 ≤ t) (q : Fin 3) (flip : Bool) (a da : ℝ → ℂ) (hD : ∀ v ∈ Icc 0 t, HasDerivAt a (da v) v)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ v ∈ Icc 0 t, ‖da v‖ ≤ C) (z : Z) :
    let s (v : ℝ) := taggedHeatClock ε v
    IntervalIntegrable (fun v =>
      da v * compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1) z +
        a v * compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1) z) volume 0 t := by
  intro s
  let R (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1) z
  let D (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1) z
  have hs : Continuous s := by unfold s taggedHeatClock; fun_prop
  have hs₀ (v : ℝ) : 0 < s v := taggedHeatClock_pos hε v
  let ψ (y : Z) := (compactDiagonalProfile4 L (δ*s t) (z-y):ℂ)
  have hψ : Continuous ψ := (Complex.continuous_ofReal.comp
    (wilsonCompactDiagonalProfile4_continuous (mul_pos hδ (hs₀ t)))).comp (continuous_const.sub continuous_id)
  let f : C(Z,ℂ) := ⟨ψ,hψ⟩
  have hR : Continuous R := by
    have h (v : ℝ) : R v = ∫ y, ψ y ∂taggedFreeThirdRaw4 (s v) q flip := by
      simp only [R,compactRelativeMeasureSmoothing4,ψ,mul_one]
    rw [funext h]
    exact continuous_iff_continuousAt.mpr fun v =>
      (taggedFreeThirdRaw4_test_hasDerivAt hε v q flip ψ hψ.measurable f.norm_coe_le_norm).continuousAt
  have hD' : Continuous D := by
    let g (d : T) := ψ (taggedThirdRelativePlacement d q flip)
    have hg : Measurable g := hψ.measurable.comp (taggedThirdRelativePlacement_measurable q flip)
    have h (v : ℝ) : D v = (2*s v) • ∫ d, angledHeatPathIntegrand4 L 1 0 (s v) d*g d := by
      simp only [D,compactRelativeMeasureSmoothing4,mul_one]
      exact taggedFreeThirdRawDerivative4_test (hs₀ v) q flip hψ.measurable
    rw [funext h]
    apply (continuous_const.mul hs).smul
    exact continuous_iff_continuousAt.mpr fun v =>
      (angledHeatPath_test_integrand_continuousAt L (u := 1) (by simp) (by simp) 0 (hs₀ v) g hg
        (fun d => f.norm_coe_le_norm (taggedThirdRelativePlacement d q flip))).comp hs.continuousAt
  have ha : ContinuousOn a (Icc 0 t) := fun v hv => (hD v hv).continuousAt.continuousWithinAt
  have hStrong : StronglyMeasurable (deriv a) := stronglyMeasurable_deriv a
  have hRestrict : (deriv a) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 t)] da :=
    (ae_restrict_mem measurableSet_Ioc).mono fun v hv => (hD v (Ioc_subset_Icc_self hv)).deriv
  obtain ⟨B,hBound⟩ := (isCompact_Icc.image_of_continuousOn hR.norm.continuousOn).bddAbove
  have hBound' (v : ℝ) (hv : v ∈ Icc 0 t) : ‖R v‖ ≤ B := hBound (mem_image_of_mem _ hv)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hBound' 0 ⟨le_rfl,ht⟩)
  have hI : IntegrableOn (fun v => da v*R v) (Ioc 0 t) := by
    let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
    haveI : IsFiniteMeasure μ := ⟨by simp [μ,Measure.restrict_apply,Real.volume_Ioc]⟩
    refine (integrable_const (C*B) (μ := μ)).mono'
      ((hStrong.aestronglyMeasurable.congr hRestrict).mul hR.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with v hv
    rw [norm_mul]
    exact mul_le_mul (hB v (Ioc_subset_Icc_self hv)) (hBound' v (Ioc_subset_Icc_self hv)) (norm_nonneg _) hC
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hI).add
    ((ha.mul hD'.continuousOn).intervalIntegrable_of_Icc ht)

theorem taggedFreeThirdPlacement4_complete_duhamel_of_derivative_bound {ε δ t : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (q : Fin 3) (flip : Bool) (a da : ℝ → ℂ) (hD : ∀ v ∈ Icc 0 t, HasDerivAt a (da v) v)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ v ∈ Icc 0 t, ‖da v‖ ≤ C) :
    let s (v : ℝ) := taggedHeatClock ε v
    let R (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v) (taggedFreeThirdRaw4 (s v) q flip) (fun _ => 1)
    let dR (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v) (taggedFreeThirdRawDerivative4 (s v) q flip) (fun _ => 1)
    ∀ x : Fin 6 → T, a t * wilsonRelativeLift (R t) x =
      a 0 * wilsonExteriorHeatTransport (δ*(s t-s 0)) (wilsonRelativeLift (R 0)) x +
      ∫ v in Ioo 0 t,
        da v * wilsonExteriorHeatTransport (δ*(s t-s v)) (wilsonRelativeLift (R v)) x +
          a v * wilsonExteriorHeatTransport (δ*(s t-s v)) (wilsonRelativeLift (dR v)) x :=
  taggedFreeThirdPlacement4_complete_duhamel hε hδ ht q flip a da hD
    (fun z => taggedFreeThirdPlacement4_fixed_derivative_integrable hε hδ ht.le q flip a da hD hC hB z)

end PAM4D
