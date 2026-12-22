import Critical.AlarmMassInitial
import Critical.AlarmMassGaussian
import Critical.LocalMaskSupply
import FixedMass.InitialMean

/-! Fourth moment of the actual clipped multiplication potential.
The field comes from the zeroth entry of the resampled tape. The
density estimate retains both the deterministic mass and the variance
of the microscopic noise test. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 830000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  {B D : ℝ} (C : ℝ)

def clipSize (i : Cutoff) (B C : ℝ) (f : FieldSample) (x : UnitTorus) :=
  ‖clampedPotential B i.strength i.ε f x - (C:ℂ)‖

theorem clipSize_measurable (B : ℝ) :
    Measurable (fun z : FieldSample × UnitTorus => clipSize i B C z.1 z.2) := by
  let h : C(ℂ,ℂ) :=
    ⟨fun z => ((max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * z.re)) : ℝ) : ℂ),
     Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min
      (continuous_const.mul Complex.continuous_re)))⟩
  have he : Continuous (fun z : FieldSample × UnitTorus => z.1 z.2) := continuous_eval
  exact ((h.continuous.comp he).sub continuous_const).norm.measurable

theorem clipSize_bound (hB : 0 ≤ B) (f : FieldSample) (x : UnitTorus) :
    clipSize i B C f x ≤ B/i.ε^2 + |C| :=
  (norm_sub_le _ _).trans (add_le_add (clampedPotential_abs_le hB _ _ _)
    (by rw [Complex.norm_real,Real.norm_eq_abs]))

private theorem four_noise (f : RealTorusL2) :
    Integrable (fun z => (W.evaluate f z)^4) (P : Measure Ω) ∧
    (∫ z, (W.evaluate f z)^4 ∂(P : Measure Ω)) ≤ (2*‖f‖)^4 := by
  have he := whiteNoise_terminal_even_abs_moment_le W f 2
  have hsqrt : Real.sqrt 4 = 2 := by
    simpa [show (2:ℝ)^2=4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  norm_num [Even.pow_abs (by decide : Even 4),hsqrt] at he
  refine ⟨?_,by nlinarith only [he]⟩
  simpa only [Even.pow_abs (by decide : Even 4)] using
    whiteNoise_terminal_abs_moment_integrable W f 4

private theorem clamp_abs {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |max (-b) (min b x)| ≤ |x| := by
  rw [abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith only [hb,abs_nonneg x])
    (neg_le.mpr (neg_le_abs _))),max_le (by linarith only [hb,abs_nonneg x])
      ((min_le_right _ _).trans (le_abs_self x))⟩

private theorem fourth_sub (x y : ℝ) : |x-y|^4 ≤ 8*(x^4+y^4) := by
  have he : |x-y|^2 ≤ 2*(x^2+y^2) := by
    rw [sq_abs]
    linarith only [sq_nonneg (x+y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) he 2,sq_nonneg (x^2-y^2)]

def noisePrice (i : Cutoff) (C D : ℝ) :=
  8*((coupling i.strength i.ε)^4 * (2*(D/i.ε^2))^4 + C^4)

theorem clipSize_integral (hB : 0 ≤ B)
    (hD : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) (x : UnitTorus) :
    (∫ z, clipSize i B C (φ.sample W i.ε z) x ^ 4 ∂(P : Measure Ω)) ≤
      noisePrice i C D := by
  let g := coupling i.strength i.ε
  let f := initialNoiseTest φ i.positive x
  obtain ⟨hi,hh⟩ := four_noise W f
  have hi' : Integrable (fun z => 8*(g^4*(W.evaluate f z)^4 + C^4)) (P : Measure Ω) :=
    ((hi.const_mul _).add (integrable_const _)).const_mul _
  have h₀ : Integrable (fun z => clipSize i B C (φ.sample W i.ε z) x ^ 4)
      (P : Measure Ω) := by
    have hm := (clipSize_measurable i C B).comp
      ((φ.measurable_sample W i.ε).prodMk (measurable_const (a := x)))
    refine memLp_one_iff_integrable.mp
      (MemLp.of_bound (hm.pow_const 4).aestronglyMeasurable ((B/i.ε^2+|C|)^4) ?_)
    filter_upwards with z
    change ‖clipSize i B C _ x ^ 4‖ ≤ _
    unfold clipSize
    rw [norm_pow,Real.norm_of_nonneg (norm_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (clipSize_bound i C hB _ _) 4
  refine (integral_mono_ae h₀ hi' ?_).trans ?_
  · filter_upwards [φ.sample_ae W i.positive x] with z hz
    change _ = _ at hz
    simp only [clipSize,clampedPotential,ContinuousMap.coe_mk,hz,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,neg_div]
    refine (fourth_sub _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add ?_ le_rfl) (by norm_num))
    have ht := pow_le_pow_left₀ (abs_nonneg _) (clamp_abs
      (by positivity : 0 ≤ B/i.ε^2) (g * W.evaluate f z)) 4
    rw [Even.pow_abs (by decide : Even 4),Even.pow_abs (by decide : Even 4),mul_pow] at ht
    exact ht
  · rw [integral_const_mul,integral_add (hi.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (hh.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (hD x) zero_le_two) 4)) (by positivity)) le_rfl) (by norm_num)

theorem tape_clipSize (hB : 0 ≤ B)
    (hD : ∀ x, ‖initialNoiseTest φ i.positive x‖ ≤ D/i.ε^2) (x : UnitTorus) :
    (∫ z, clipSize i B C (m.entry W φ i r 0 z) x ^ 4 ∂(supply P)) ≤
      noisePrice i C D := by
  have hm := ((clipSize_measurable i C B).comp
    (measurable_id.prodMk (measurable_const (a := x)))).pow_const 4
  have hh : Measurable (fun f => clipSize i B C f x ^ 4) := hm
  rw [← integral_map (m.entry_measurable W φ i r 0).aemeasurable hh.aestronglyMeasurable,
    m.entry_law_zero W φ i r,
    integral_map (φ.measurable_sample W _).aemeasurable hh.aestronglyMeasurable]
  exact clipSize_integral W φ i C hB hD x

end Critical.Shield.Alarm.Mass
