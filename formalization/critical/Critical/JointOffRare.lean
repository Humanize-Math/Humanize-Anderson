import Critical.JointOffJumpWeight

/-! The local activation estimate controls all absolute moments of
a bounded jump, including moment orders comparable to the cutoff. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {β L A b : ℝ} {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem near_large (hβ : 0 < β) :
    ∀ᶠ L : ℝ in atTop, (2*(48*L+3)+1)^4*Real.exp (-(β/2)*L) ≤ Real.exp (-(β/4*L)) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((4:ℕ):ℝ) (β/4)
    (by positivity)).const_mul ((103:ℝ)^4)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with L h hL
  have hl := zero_lt_one.trans_le hL
  have hh : (2*(48*L+3)+1)^4 ≤ (103*L)^4 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 4
  have he : (103*L)^4 * Real.exp (-(β/4)*L) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul,mul_pow,mul_assoc] using h
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)).trans ?_
  rw [show -(β/2)*L = -(β/4)*L + -(β/4*L) by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) he

theorem exp_to_pow (hb : 0 < b) (hl : 0 < L) {p : ℕ} (hp : 0 < p) :
    Real.exp (-(b*L)) ≤ (p/(b*L):ℝ)^p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have h : b*L/p ≤ Real.exp (b*L/p) := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)
  have he := pow_le_pow_left₀ (by positivity) h p
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hp'.ne'] at he
  rw [Real.exp_neg,← inv_div,inv_pow]
  exact inv_anti₀ (by positivity) he

theorem rare_moment (hA : 0 ≤ A) (hb : 0 < b) (hl : 1 ≤ L)
    {X : Z → ℝ} (hm : Measurable X) (hu : ∀ z, |X z| ≤ A)
    {E : Set Z} (he : μ.real E ≤ Real.exp (-(b*L)))
    (hs : ∀ z ∉ E, |X z| ≤ A*Real.exp (-(b*L))) {p : ℕ} (hp : 0 < p) (k : ℕ) :
    Integrable (fun z => |X z|^p) μ ∧ (∫ z, |X z|^p ∂μ) ≤ scalar (2*A/b) L k p ^ p := by
  let T := toMeasurable μ E
  let e := Real.exp (-(b*L))
  have hl' := zero_lt_one.trans_le hl
  have ht : MeasurableSet T := measurableSet_toMeasurable μ E
  have hm' : μ.real T ≤ e := by unfold T; rw [measureReal_def,measure_toMeasurable]; exact he
  have he' : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ b*L))
  have hi : Integrable (fun z => |X z|^p) μ := by
    refine (integrable_const (A^p)).mono' (hm.abs.pow_const p).aestronglyMeasurable ?_
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ |X z|^p)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu z) p
  let Y := T.indicator (fun _ => A^p)
  have hy : Integrable Y μ := (integrable_const _).indicator ht
  have hY (z) : |X z|^p ≤ A^p*e + Y z := by
    unfold Y
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hu z) p).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (Real.exp_nonneg _)))
    rw [indicator_of_not_mem hz,add_zero]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hs z (fun h => hz (subset_toMeasurable _ _ h))) p).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (Real.exp_nonneg _) he' hp.ne') (by positivity)
  refine ⟨hi,(integral_mono hi ((integrable_const _).add hy) hY).trans ?_⟩
  simp only [Pi.add_apply,integral_add (integrable_const _) hy,integral_const,
    measureReal_univ_eq_one,one_smul,Y,integral_indicator ht,setIntegral_const,smul_eq_mul]
  rw [one_mul,show (μ.restrict T).real univ = μ.real T by simp [Measure.real]]
  have hlog := Real.log_nonneg hl
  have hd : 2*A*(p/(b*L)) ≤ scalar (2*A/b) L k p := by
    rw [scalar,show 2*A*(p/(b*L)) = 2*A/b/L*p by ring]
    exact le_add_of_nonneg_left (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd p)
  rw [mul_pow,mul_pow]
  have h₂ : (2:ℝ) ≤ 2^p := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hA p))
    (exp_to_pow hb hl' hp) (Real.exp_nonneg _) (by positivity)
  exact (add_le_add (le_refl (A^p*e)) (mul_le_mul_of_nonneg_right hm' (pow_nonneg hA p))).trans
    ((le_of_eq (by unfold e; ring)).trans h₃)

end Critical.Shield.Alarm.OffBall.Source
