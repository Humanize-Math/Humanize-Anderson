import Critical.AlarmMassGaussian

/-! Paying the clipping exceptional set at its actual probability.
The independent constant mode is unbounded, so a fourth moment is
used for this part. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

include W in
theorem fourth :
    Integrable (fun z : Space Ω => z.2^4) (law P : Measure (Space Ω)) ∧
    (∫ z, z.2^4 ∂(law P : Measure (Space Ω))) ≤ 16 := by
  let c := torusConstantNoiseTest 1
  let μ := (law P : Measure (Space Ω))
  have hi : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
  have hc : ‖c‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg c]
  have hm : μ.map Prod.snd = (P : Measure Ω).map (W.evaluate c) := by
    change ((Seed.product P : Measure (ℕ → Ω)).prod (gaussianReal 0 1)).map Prod.snd = _
    rw [Measure.map_snd_prod,measure_univ,one_smul,whiteNoise_eval_unitLaw W c hc,
      uvNormalMeasure_eq_gaussian]
  have hmap (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ z, f z.2 ∂μ) = ∫ z, f (W.evaluate c z) ∂(P : Measure Ω) := by
    rw [← integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,hm,
      integral_map (W.measurable_evaluate c).aemeasurable hf.aestronglyMeasurable]

  let f (z : ℝ) := z^4
  have hf : Measurable f := measurable_id.pow_const _
  have hs : Integrable f ((P : Measure Ω).map (W.evaluate c)) := by
    refine (integrable_map_measure hf.aestronglyMeasurable
      (W.measurable_evaluate c).aemeasurable).mpr ?_
    simpa only [f,Function.comp_def,Even.pow_abs (by decide : Even 4)]
      using whiteNoise_terminal_abs_moment_integrable W c 4
  rw [← hm] at hs
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).mp hs,?_⟩
  rw [hmap (fun x => x^4) (measurable_id.pow_const _)]
  have he := whiteNoise_terminal_even_abs_moment_le W c 2
  have hsqrt : Real.sqrt 4 = 2 := by
    simpa [show (2:ℝ)^2=4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  norm_num [hc,Even.pow_abs (by decide : Even 4),hsqrt] at he
  exact he

def price (A g N : ℝ) :=
  (2*A^2+2*g^2*Real.exp (90*N))*Real.exp (-180*N) + 2*g^2*Real.exp (-(90*N))*16

private theorem point {A g y t x : ℝ} (ht : 0 < t) (hx : |x+g*y| ≤ A) :
    x^2 ≤ 2*A^2+2*g^2*t + 2*g^2*t⁻¹*y^4 := by
  have hh : y^2 ≤ t+t⁻¹*y^4 := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
    nlinarith only [sq_nonneg (t-y^2),sq_nonneg t,sq_nonneg (y^2)]
  have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hi
  nlinarith only [hi,sq_nonneg (x+2*g*y),mul_le_mul_of_nonneg_left hh (sq_nonneg g)]

include W in
theorem exceptional {X : Space Ω → ℝ} {S : Set (Space Ω)} {N A g : ℝ}
    (hs : (law P : Measure (Space Ω)).real S ≤ Real.exp (-180*N))
    (hm : Measurable X)
    (hx : ∀ᵐ z ∂(law P : Measure (Space Ω)), z ∉ S → X z = 0)
    (hb : ∀ z, |X z+g*z.2| ≤ A) :
    Integrable (fun z => X z^2) (law P : Measure (Space Ω)) ∧
    (∫ z, X z^2 ∂(law P : Measure (Space Ω))) ≤ price A g N := by
  let μ := (law P : Measure (Space Ω))
  let T := toMeasurable μ S
  let C := 2*A^2+2*g^2*Real.exp (90*N)
  let d := 2*g^2*Real.exp (-(90*N))
  let H (z : Space Ω) := T.indicator (fun _ => C) z + d*z.2^4
  have hC : 0 ≤ C := by unfold C; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  obtain ⟨hi,hj⟩ := fourth W
  have hu := (integrable_const (μ := μ) C).indicator ht
  have hh : Integrable H μ := hu.add (hi.const_mul d)
  have he : ∀ᵐ z ∂μ, X z^2 ≤ H z := by
    filter_upwards [hx] with z hz
    unfold H
    by_cases h : z ∈ T
    · rw [Set.indicator_of_mem h]
      unfold d
      rw [Real.exp_neg]
      exact point (Real.exp_pos _) (hb z)
    · rw [Set.indicator_of_not_mem h,hz (fun e => h (subset_toMeasurable μ S e))]
      rw [zero_pow (by decide : 2 ≠ 0),zero_add]
      positivity
  have hI : Integrable (fun z => X z^2) μ := hh.mono' (hm.pow_const _).aestronglyMeasurable
    (he.mono fun z hz => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hz)
  refine ⟨hI,(integral_mono_ae hI hh he).trans ?_⟩
  unfold H
  rw [integral_add hu (hi.const_mul _),integral_indicator ht,setIntegral_const,smul_eq_mul,
    integral_const_mul,mul_comm (μ.real T)]
  have hm' : μ.real T = μ.real S := by unfold T; rw [measureReal_def,measureReal_def,measure_toMeasurable]
  rw [hm']
  exact add_le_add (mul_le_mul_of_nonneg_left hs hC) (mul_le_mul_of_nonneg_left hj hd)

end Critical.Shield.Alarm.Mass
