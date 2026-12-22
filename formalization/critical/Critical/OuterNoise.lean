import Critical.StayOuter
import Critical.StayTrace
import FixedMass.PhysicalTerminalNoiseMode
import FixedMass.QuadraticTightnessNoiseHeat
import PAM4D.NoiseMollifierBounds

/-!
# Unclipped noise in the outer first-contact argument

The source is the actual multiplication operator applied to the constant
mode. Every entry has two real white-noise tests with norms at most one.
For the full energy, a sufficiently small mollifier fits in a translated
fundamental cell, so each point has the same Euclidean test variance.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

def noise (i : Cutoff) (x : Ω) : UnitTorusL2 :=
  torusMultiplication (φ.sample W i.ε x) oneMode

private theorem component_le (k : Grid 4) (b : Bool) :
    ‖ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ
      (unitTorusMicroscopicModeTest k 0 b)‖^2 ≤ 1 := by
  let f := unitTorusMicroscopicModeTest k 0 b
  have hb (x : UnitTorus) : |f x| ≤ 1 := by
    have h : ‖torusOperatorModeFn 1 (0-k) x‖ = 1 := by
      simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]
    cases b
    · exact (Complex.abs_re_le_norm _).trans_eq h
    · exact (Complex.abs_im_le_norm _).trans_eq h
  let v := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ f
  change ‖v‖^2 ≤ 1
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ ≤ ∫ _ : UnitTorus, (1:ℝ) := by
      refine integral_mono_ae (L2.integrable_inner v v) (integrable_const _) ?_
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
        (volume : Measure UnitTorus) f] with x hx
      change v x = f x at hx
      rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hb x)
    _ = _ := by simp

private theorem white_square (a : RealTorusL2) :
    Integrable (fun x => W.evaluate a x ^ 2) (P : Measure Ω) ∧
    (∫ x, W.evaluate a x ^ 2 ∂(P : Measure Ω)) = ‖a‖^2 := by
  constructor
  · simpa [sq_abs] using W.integrable_even_abs a 1
  · rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using W.integral_noise_product a a

private theorem component_second (i : Cutoff) (k : Grid 4) (b : Bool) :
    let F (x : Ω) := modeComponentValue b ((torusOperatorFourierBasis 1).repr (noise φ W i x) k)
    Integrable (fun x => F x ^ 2) (P : Measure Ω) ∧
    (∫ x, F x ^ 2 ∂(P : Measure Ω)) ≤ 1 := by
  intro F
  let f := unitTorusMicroscopicModeTest k 0 b
  let a : RealTorusL2 := ∫ y, f y • φ.test i.positive y
  have he : F =ᵐ[(P : Measure Ω)] W.evaluate a := by
    filter_upwards [ae_integral_mollified_actual_noise_test W φ i.positive f] with x hx
    have h := normalized_microscopicModeComponent_eq_integral φ W i.ε
      (g := 1) one_ne_zero k 0 b x
    simp only [Complex.ofReal_one,inv_one,one_mul,one_smul] at h
    dsimp only [F]
    rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply]
    exact h.trans hx
  have hs : (fun x => F x ^ 2) =ᵐ[(P : Measure Ω)] fun x => W.evaluate a x ^ 2 :=
    he.fun_comp (· ^ (2 : ℕ))
  refine ⟨(white_square W a).1.congr hs.symm,?_⟩
  rw [integral_congr_ae hs,(white_square W a).2]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mollified_averagedTest_le φ i.positive f) 2).trans
    (component_le k b)

theorem noise_variance (i : Cutoff) :
    Stay.Variance P (noise φ W i) (fun _ => 2) := by
  have h (k : Grid 4) :
      Integrable (fun x => ‖(torusOperatorFourierBasis 1).repr (noise φ W i x) k‖^2)
          (P : Measure Ω) ∧
      (∫ x, ‖(torusOperatorFourierBasis 1).repr (noise φ W i x) k‖^2 ∂(P : Measure Ω)) ≤ 2 := by
    have hr := component_second φ W i k false
    have hi := component_second φ W i k true
    have he (z : ℂ) : ‖z‖^2 =
        modeComponentValue false z ^ 2 + modeComponentValue true z ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp [modeComponentValue,sq]
    simp_rw [he]
    refine ⟨hr.1.add hi.1,?_⟩
    rw [integral_add hr.1 hi.1]
    exact (add_le_add hr.2 hi.2).trans (by norm_num)
  exact ⟨fun k => (h k).1,fun k => (h k).2⟩

private theorem noise_norm_sq (i : Cutoff) (ω : Ω) :
    ‖noise φ W i ω‖^2 = ∫ y, ‖φ.sample W i.ε ω y‖^2 := by
  rw [← complexL2_integral_norm_sq]
  have h : ⇑oneMode =ᵐ[(volume : Measure UnitTorus)] fun _ => 1 := by
    simpa only [oneMode,inv_one,one_pow,Complex.ofReal_one] using torusOperatorMode_zero_coe (L := 1)
  apply integral_congr_ae
  filter_upwards [h,torusMultiplication_coe (φ.sample W i.ε ω) oneMode] with y hy hmul
  simp only [noise,hmul,hy,mul_one]

/-- In the non-overlapping regime the pointwise variance does not depend
on the point. The proof passes through the centered cell embedding. -/
theorem noise_second (i : Cutoff) (hcell : i.ε * φ.radius < 1 / 2) :
    Stay.Second (P : Measure Ω) (noise φ W i)
      (((2 * φ.radius)^2 * φ.bound)^2 / i.ε^4) := by
  let a (y : UnitTorus) := microscopicNoiseTest i.positive φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded y
  let hmeas := realMollifierDilation4_measurable i.ε φ.smooth.continuous.measurable
  let hsupp := realMollifierDilation4_support i.positive φ.support
  let hbnd := realMollifierDilation4_abs_bound i.positive φ.bounded
  let u := euclideanMollifierNoiseTest hmeas hsupp hbnd 0
  have hr := mul_nonneg i.positive.le φ.radius_nonneg
  have he (y : UnitTorus) : ‖a y‖ = ‖u‖ :=
    periodicMollifierNoiseTest_norm_eq le_rfl hr hmeas hsupp hbnd hcell y
  let F (y : UnitTorus) (x : Ω) := ‖φ.sample W i.ε x y‖^2
  have hF (y : UnitTorus) :
      Integrable (F y) (P : Measure Ω) ∧ (∫ x, F y x ∂(P : Measure Ω)) = ‖u‖^2 := by
    have heq : F y =ᵐ[(P : Measure Ω)] fun x => W.evaluate (a y) x ^ 2 := by
      filter_upwards [φ.sample_ae W i.positive y] with x hx
      simp only [F,hx,Complex.norm_real,Real.norm_eq_abs,sq_abs,a]
    exact ⟨(white_square W (a y)).1.congr heq.symm,
      (integral_congr_ae heq).trans ((white_square W (a y)).2.trans (congrArg (· ^ 2) (he y)))⟩
  have hm : Measurable (Function.uncurry F) := by
    have hEval : Continuous (fun z : C(UnitTorus, ℂ) × UnitTorus => z.1 z.2) := continuous_eval
    exact (hEval.measurable.comp
      (((φ.measurable_sample W i.ε).comp measurable_snd).prodMk measurable_fst)).norm.pow_const 2
  have hi : Integrable (Function.uncurry F)
      ((volume : Measure UnitTorus).prod (P : Measure Ω)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨.of_forall fun y => (hF y).1,(integrable_const (‖u‖^2)).congr ?_⟩
    filter_upwards with y
    rw [← (hF y).2]
    exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  constructor
  · simp_rw [noise_norm_sq]
    exact hi.integral_prod_right
  · simp_rw [noise_norm_sq]
    change (∫ x, ∫ y, F y x ∂(volume : Measure UnitTorus) ∂(P : Measure Ω)) ≤ _
    rw [← integral_integral_swap hi]
    simp_rw [fun y => (hF y).2]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    have hb : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
    have hp := i.positive
    refine (pow_le_pow_left₀ (norm_nonneg _)
      (euclideanMollifierNoiseTest_norm_le hmeas hr
        (div_nonneg hb (pow_nonneg hp.le 4)) hsupp hbnd 0) 2).trans_eq ?_
    field_simp
    ring

theorem noise_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ i, Record.Corridor N i →
      Stay.Second (P : Measure Ω) (noise φ W i) (C/i.ε^4) := by
  refine ⟨((2 * φ.radius)^2 * φ.bound)^2,sq_nonneg _,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2 * φ.radius))]
    with N hn
  intro i hi
  apply noise_second
  have he : Real.exp N = 1 / i.ε := by
    rw [← hi.length]
    exact Real.exp_log (one_div_pos.mpr i.positive)
  rw [he,lt_div_iff₀ i.positive] at hn
  linarith

end Critical.Trajectory.FirstContact.Outer
