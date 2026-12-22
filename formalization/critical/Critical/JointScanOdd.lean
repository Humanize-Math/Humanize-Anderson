import Critical.JointScanBoot
import FixedMass.PhysicalCoupledRegionalLinearProbe

/-! The mean of the clipped linear field is exactly zero. The proof
only uses symmetry of single-coordinate Gaussian laws. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 222000


variable {B a : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)

theorem odd_clip (hB : 0 ≤ B) (x : ℝ) :
    max (-B) (min B (a*(-x))) = -max (-B) (min B (a*x)) := by
  rw [mul_neg]
  rcases le_or_gt B (a*x) with h|h
  · rw [min_eq_left h,min_eq_right (show -(a*x) ≤ B by linarith),
      max_eq_left (show -(a*x) ≤ -B by linarith),max_eq_right (show -B ≤ B by linarith)]
  rw [min_eq_right h.le]
  rcases le_or_gt (-B) (a*x) with h'|h'
  · rw [max_eq_right h',min_eq_right (by linarith),max_eq_right (by linarith)]
  rw [max_eq_left h'.le,min_eq_left (by linarith),max_eq_right (by linarith),neg_neg]

theorem gaussian_odd (hB : 0 ≤ B) (f : RealTorusL2) (a : ℝ) :
    (∫ z, ((max (-B) (min B (a*W.evaluate f z)):ℝ):ℂ) ∂(P:Measure Ω)) = 0 := by
  let T (x : ℝ) : ℂ := (max (-B) (min B (a*x)) : ℝ)
  have ht : Measurable T := (show Continuous T by unfold T; fun_prop).measurable
  let σ := (‖f‖^2).toNNReal
  have hn : (gaussianReal 0 σ).map (fun x => -x) = gaussianReal 0 σ := by
    have hh := gaussianReal_map_const_mul (μ:=0) (v:=σ) (-1)
    have h₁ : (⟨(-1:ℝ)^2,sq_nonneg _⟩:ℝ≥0) = 1 := by ext; norm_num
    simpa only [h₁,one_mul,mul_zero,neg_one_mul] using hh
  have h : (∫ x, T x ∂gaussianReal 0 σ) = -(∫ x, T x ∂gaussianReal 0 σ) := by
    have he := integral_map (μ:=gaussianReal 0 σ) measurable_neg.aemeasurable
      (ht.aestronglyMeasurable (μ:=(gaussianReal 0 σ).map (fun x => -x)))
    rw [hn] at he
    refine he.trans ?_
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    unfold T
    rw [odd_clip hB,Complex.ofReal_neg]
  change (∫ z, T (W.evaluate f z) ∂(P:Measure Ω)) = 0
  rw [← integral_map (W.measurable_evaluate f).aemeasurable ht.aestronglyMeasurable,
    whiteNoise_evaluate_gaussianReal_law W f]
  exact (mul_eq_zero.mp (show (2:ℂ)*(∫ x, T x ∂gaussianReal 0 σ) = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left (by norm_num)

def field (B : ℝ) (z : Ω × ℝ) : FieldSample :=
  clampedPotential B i.strength i.ε (Resampling.field φ W i z)

theorem field_int (hB : 0 ≤ B) :
    Integrable (field W φ i B) (normalProduct P : Measure (Ω × ℝ)) := by
  let clip : C(ℂ, ℂ) :=
    ⟨fun z => ((max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * z.re)) : ℝ) : ℂ),
     Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
       (continuous_const.mul Complex.continuous_re)))⟩
  have hc : Continuous (clampedPotential B i.strength i.ε) := ContinuousMap.continuous_postcomp clip
  have hm : Measurable (field W φ i B) := hc.measurable.comp (Resampling.field_measurable φ W i)
  refine (integrable_const (B/i.ε^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  exact (ContinuousMap.norm_le _ (by positivity)).mpr (clampedPotential_abs_le hB _ _)

theorem field_zero (hB : 0 ≤ B) :
    (∫ z, field W φ i B z ∂(normalProduct P : Measure (Ω × ℝ))) = 0 := by
  ext1 x
  let T : FieldSample →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ x
  change T (∫ z, field W φ i B z ∂(normalProduct P : Measure (Ω × ℝ))) = 0
  rw [← T.integral_comp_comm (field_int W φ i hB)]
  let Y (f : FieldSample) := clampedPotential B i.strength i.ε f x
  have hm : Measurable Y := by
    change Measurable (fun f : FieldSample =>
      ((max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * (f x).re)) : ℝ) : ℂ))
    apply Continuous.measurable
    fun_prop
  change (∫ z, Y (Resampling.field φ W i z) ∂(normalProduct P : Measure (Ω × ℝ))) = _
  rw [← integral_map (Resampling.field_measurable φ W i).aemeasurable hm.aestronglyMeasurable,
    Resampling.field_law,integral_map (φ.measurable_sample W i.ε).aemeasurable hm.aestronglyMeasurable]
  have hb : 0 ≤ B/i.ε^2 := by positivity
  let f := microscopicNoiseTest i.positive φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded x
  refine Eq.trans ?_ (gaussian_odd W hb f (coupling i.strength i.ε))
  apply integral_congr_ae
  filter_upwards [φ.sample_ae W i.positive x] with z hz
  change ((max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε *
    (φ.sample W i.ε z x).re)) : ℝ) : ℂ) = _
  rw [hz,Complex.ofReal_re,neg_div]

end Critical.Shield.Alarm.OffBall.Source.Boot
