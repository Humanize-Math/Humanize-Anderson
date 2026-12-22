import Critical.AlarmMassRare
import Critical.FastWaveVariance

noncomputable section
namespace Critical.LinearFlow.Meter.Noise
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass
open scoped FixedMass InnerProductSpace
local instance fastRareOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

theorem standard :
    MemLp (constantMode W) 2 (P : Measure Ω) ∧ variance (constantMode W) (P : Measure Ω) = 1 := by
  let c := torusConstantNoiseTest 1
  have he : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
  have hh := whiteNoise_terminal_memLp_two W c
  refine ⟨hh,?_⟩
  change variance (W.evaluate c) (P : Measure Ω) = 1
  rw [variance_def' hh]
  change (∫ z, (W.evaluate c z)^2 ∂(P : Measure Ω)) - (∫ z, W.evaluate c z ∂(P : Measure Ω))^2 = 1
  rw [whiteNoise_terminalMean_eq_zero W c,zero_pow (by decide : 2 ≠ 0),sub_zero]
  simpa only [sq,he] using W.integral_noise_product c c

theorem noise_four :
    Integrable (fun z => constantMode W z ^ 4) (P : Measure Ω) ∧
    (∫ z, constantMode W z ^ 4 ∂(P : Measure Ω)) ≤ 16 := by
  let c := torusConstantNoiseTest 1
  have hi : ⟪c,c⟫_ℝ = 1 := torusConstantNoiseTest_inner_self (L := 1)
  have hc : ‖c‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg c]
  constructor
  · simpa only [constantMode,Even.pow_abs (by decide : Even 4)]
      using whiteNoise_terminal_abs_moment_integrable W c 4
  have he := whiteNoise_terminal_even_abs_moment_le W c 2
  have hsqrt : Real.sqrt 4 = 2 := by
    simpa [show (2:ℝ)^2=4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  norm_num [hc,Even.pow_abs (by decide : Even 4),hsqrt] at he
  exact he

private theorem rare_point {A g y t x : ℝ} (ht : 0 < t) (hx : |x+g*y| ≤ A) :
    x^2 ≤ 2*A^2+2*g^2*t + 2*g^2*t⁻¹*y^4 := by
  have hh : y^2 ≤ t+t⁻¹*y^4 := by
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne']
    nlinarith only [sq_nonneg (t-y^2),sq_nonneg t,sq_nonneg (y^2)]
  have hi := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hi
  nlinarith only [hi,sq_nonneg (x+2*g*y),mul_le_mul_of_nonneg_left hh (sq_nonneg g)]

theorem exceptional {X : Ω → ℝ} {S : Set Ω} {N A g : ℝ}
    (hs : (P : Measure Ω).real S ≤ Real.exp (-180*N))
    (hm : Measurable X)
    (hx : ∀ᵐ z ∂(P : Measure Ω), z ∉ S → X z = 0)
    (hb : ∀ᵐ z ∂(P : Measure Ω), |X z+g*constantMode W z| ≤ A) :
    Integrable (fun z => X z^2) (P : Measure Ω) ∧
    (∫ z, X z^2 ∂(P : Measure Ω)) ≤ Shield.Alarm.Mass.price A g N := by
  let μ := (P : Measure Ω)
  let T := toMeasurable μ S
  let C := 2*A^2+2*g^2*Real.exp (90*N)
  let d := 2*g^2*Real.exp (-(90*N))
  let H (z : Ω) := T.indicator (fun _ => C) z + d*(constantMode W z)^4
  have hC : 0 ≤ C := by unfold C; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  obtain ⟨hi,hj⟩ := noise_four W
  have hu := (integrable_const (μ := μ) C).indicator ht
  have hh : Integrable H μ := hu.add (hi.const_mul d)
  have he : ∀ᵐ z ∂μ, X z^2 ≤ H z := by
    filter_upwards [hx,hb] with z hz hb'
    unfold H
    by_cases h : z ∈ T
    · rw [Set.indicator_of_mem h]
      unfold d
      rw [Real.exp_neg]
      exact rare_point (Real.exp_pos _) hb'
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

end Critical.LinearFlow.Meter.Noise

