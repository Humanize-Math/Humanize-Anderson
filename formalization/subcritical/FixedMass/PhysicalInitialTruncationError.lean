import FixedMass.InitialMean
import FixedMass.QuadraticTightnessTerminalCumulants

/-! The centred, unbounded multiplication error of the initial clamp in
v9, §5.2. Squaring the Gaussian input pays for the excess above a
positive clamp level, yielding a bound linear in the moment order. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def physicalInitialTruncationError (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε : ℝ)
    (ω : Ω) (x : UnitTorus) : ℝ :=
  initialClampedValue φ W B strength ε ω x - coupling strength ε*(φ.sample W ε ω x).re

theorem measurable_physicalInitialTruncationError (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (B strength ε : ℝ) :
    Measurable (uncurry (physicalInitialTruncationError φ W B strength ε)) := by
  have hEval : Continuous (fun z : C(UnitTorus, ℂ) × UnitTorus ↦ z.1 z.2) := continuous_eval
  have hSample : Measurable (fun z : Ω × UnitTorus ↦ φ.sample W ε z.1 z.2) :=
    hEval.measurable.comp
      (((φ.measurable_sample W ε).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_initialClampedValue φ W B strength ε).sub
    (measurable_const.mul (Complex.continuous_re.measurable.comp hSample))

private theorem abs_clamp_sub_le_sq {T : ℝ} (hT : 0 < T) (a : ℝ) :
    |max (-T) (min T a)-a| ≤ a^2/(4*T) := by
  apply (le_div_iff₀ (by positivity)).2
  by_cases hi : a ≤ T
  · rw [min_eq_right hi]
    by_cases hj : -T ≤ a
    · rw [max_eq_right hj,sub_self,abs_zero,zero_mul]
      exact sq_nonneg _
    · have hlt : a < -T := lt_of_not_ge hj
      rw [max_eq_left hlt.le,abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      nlinarith only [sq_nonneg (a+2*T)]
  · have hlt : T < a := lt_of_not_ge hi
    rw [min_eq_left hlt.le,max_eq_right (by linarith only [hT]),
      abs_of_nonpos (sub_nonpos.mpr hlt.le)]
    nlinarith only [sq_nonneg (a-2*T)]

theorem integral_physicalInitialTruncationError_zero [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B : ℝ} (hB : 0 ≤ B) (strength : ℝ) {ε : ℝ} (hε : 0 < ε) (x : UnitTorus) :
    (∫ ω, physicalInitialTruncationError φ W B strength ε ω x ∂P) = 0 := by
  let g := coupling strength ε
  let f := initialNoiseTest φ hε x
  have hR : (fun ω ↦ (φ.sample W ε ω x).re) =ᵐ[P] W.evaluate f := by
    filter_upwards [φ.sample_ae W hε x] with ω hω
    simpa only [f,initialNoiseTest,Complex.ofReal_re] using congrArg Complex.re hω
  have hRI := ((whiteNoise_terminal_memLp_two W f).integrable (by norm_num)).congr hR.symm
  have hYI : Integrable (fun ω ↦ initialClampedValue φ W B strength ε ω x) P := by
    apply (integrable_const (B/ε^2)).mono'
    · exact ((measurable_initialClampedValue φ W B strength ε).comp
        (measurable_id.prodMk (measurable_const (a := x)))).aestronglyMeasurable
    · exact ae_of_all _ fun ω ↦ initialClampedValue_abs_le φ W hB strength ε ω x
  unfold physicalInitialTruncationError
  rw [integral_sub hYI (hRI.const_mul g),integral_initialClampedValue φ W hB strength hε x,
    integral_const_mul,integral_congr_ae hR,whiteNoise_terminalMean_eq_zero W f,mul_zero,sub_zero]

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_integral_physicalInitialTruncationError_pow_le
    (φ : UnitTorusMollifier) {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength : ℝ} (hε : 0 < ε),
      ε * (2 * (φ.radius + 3)) < 1 → ∀ (x : UnitTorus) (n : ℕ),
      Integrable (fun ω ↦ |(c*ε)^2*physicalInitialTruncationError φ W B strength ε ω x|^n) P ∧
      (∫ ω, |(c*ε)^2*physicalInitialTruncationError φ W B strength ε ω x|^n ∂P)
        ≤ (C*(coupling strength ε)^2*(n : ℝ))^n := by
  obtain ⟨D,hD,hNorm⟩ := φ.exists_initialNoiseTest_scale
  refine ⟨c^2*D^2/(2*B),by positivity,?_⟩
  intro Ω _ P W ε strength hε hClear x n
  let g := coupling strength ε
  let T := B/ε^2
  let d := (c*ε)^2*g^2/(4*T)
  let f := initialNoiseTest φ hε x
  let Y (ω : Ω) := (c*ε)^2*physicalInitialTruncationError φ W B strength ε ω x
  have hT : 0 < T := by dsimp only [T]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hY : Measurable Y := ((measurable_physicalInitialTruncationError φ W B strength ε).comp
    (measurable_id.prodMk (measurable_const (a := x)))).const_mul _
  have hP : ∀ᵐ ω ∂P, |Y ω|^n ≤ d^n*|W.evaluate f ω|^(2*n) := by
    filter_upwards [φ.sample_ae W hε x] with ω hω
    have hRe : (φ.sample W ε ω x).re = W.evaluate f ω := by
      simpa only [f,initialNoiseTest,Complex.ofReal_re] using congrArg Complex.re hω
    have hPoint : |Y ω| ≤ d*|W.evaluate f ω|^2 := by
      change |(c*ε)^2*(max (-B/ε^2) (min T (g*(φ.sample W ε ω x).re))-
        g*(φ.sample W ε ω x).re)| ≤ _
      rw [neg_div,← show T = B/ε^2 from rfl,hRe,abs_mul,abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (abs_clamp_sub_le_sq hT _) (sq_nonneg _)).trans_eq ?_
      rw [sq_abs,mul_pow]
      dsimp only [d]
      ring
    exact (pow_le_pow_left₀ (abs_nonneg _) hPoint n).trans_eq (by rw [mul_pow,pow_mul])
  have hJ : Integrable (fun ω ↦ d^n*|W.evaluate f ω|^(2*n)) P :=
    (W.integrable_even_abs f n).const_mul _
  have hI : Integrable (fun ω ↦ |Y ω|^n) P :=
    hJ.mono' (hY.abs.pow_const n).aestronglyMeasurable (hP.mono fun ω hω ↦ by
      rwa [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)])
  refine ⟨hI,(integral_mono_ae hI hJ hP).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (whiteNoise_terminal_even_abs_moment_le W f n) (pow_nonneg hd _)).trans ?_
  rw [pow_mul,mul_pow,Real.sq_sqrt (by positivity),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hN := pow_le_pow_left₀ (norm_nonneg _) (hNorm ε hε hClear x) 2
  change ‖f‖^2 ≤ (D/ε^2)^2 at hN
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by positivity)) hd).trans_eq ?_
  dsimp only [d,T]
  field_simp [hB.ne',hε.ne'] <;> ring

end FixedMass
