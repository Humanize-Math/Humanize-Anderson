import Critical.OuterChaosTransfer
import Critical.OuterNoise

/-!
# A spatial multiplication estimate from scalar Gaussian moments

The spatial Fourier sum is continuous for each realization. Its squared
norm has integral equal to the sum of the coefficient energies. Applying
the scalar estimate at each point gives integrability on the product
space before exchanging the two integrals.
-/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

def noiseCost (φ : UnitTorusMollifier) := 6 * ((2 * φ.radius)^2 * φ.bound)^2

theorem noiseCost_nonneg (φ : UnitTorusMollifier) : 0 ≤ noiseCost φ :=
  mul_nonneg (by norm_num) (sq_nonneg _)

private theorem wave_ae (t : Finset (Grid 4)) (z : Grid 4 → ℂ) :
    ⇑(∑ k ∈ t, z k • torusOperatorMode 1 k) =ᵐ[(volume : Measure UnitTorus)]
      fun y => ∑ k ∈ t, torusOperatorModeFn 1 k y * z k := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    filter_upwards [ih,torusOperatorMode_coe (L := 1) k,
      Lp.coeFn_smul (z k) (torusOperatorMode 1 k),
      Lp.coeFn_add (z k • torusOperatorMode 1 k) (∑ i ∈ t, z i • torusOperatorMode 1 i)]
      with y h h₁ h₂ h₃
    rw [h₃,Pi.add_apply,h,h₂,Pi.smul_apply,h₁,smul_eq_mul,mul_comm (z k)]

private theorem wave_energy (t : Finset (Grid 4)) (z : Grid 4 → ℂ) :
    (∫ y, ‖∑ k ∈ t, torusOperatorModeFn 1 k y * z k‖^2) = ∑ k ∈ t, ‖z k‖^2 := by
  have he := (wave_ae t z).fun_comp (fun a => ‖a‖^2)
  refine (integral_congr_ae he.symm).trans ((complexL2_integral_norm_sq _).trans ?_)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
    (∑ k ∈ t, z k • torusOperatorMode 1 k)).symm.trans ?_
  rw [(torusOperatorMode_orthonormal 1).inner_sum z z]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {a : Setup Ω}

private theorem noise_point (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (hc : i.ε * φ.radius < 1 / 2) (y : UnitTorus) :
    ∃ v : RealTorusL2,
      ((fun x => ‖φ.sample W i.ε x y‖^2) =ᵐ[(P : Measure Ω)] fun x => W.evaluate v x ^ 2) ∧
      6 * (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω)) ≤ noiseCost φ / i.ε^4 := by
  let v := microscopicNoiseTest i.positive φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded y
  refine ⟨v,?_,?_⟩
  · filter_upwards [φ.sample_ae W i.positive y] with x hx
    simp only [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs,v]
  have he : (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω)) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using W.integral_noise_product v v
  let hmeas := realMollifierDilation4_measurable i.ε φ.smooth.continuous.measurable
  let hsupp := realMollifierDilation4_support i.positive φ.support
  let hbnd := realMollifierDilation4_abs_bound i.positive φ.bounded
  have hb : 0 ≤ φ.bound := (abs_nonneg _).trans (φ.bounded 0)
  have hp := i.positive
  have hr := mul_nonneg hp.le φ.radius_nonneg
  have hu : ‖v‖ ≤ (2 * (i.ε * φ.radius))^2 * (φ.bound / i.ε^4) :=
    (periodicMollifierNoiseTest_norm_eq le_rfl hr hmeas hsupp hbnd hc y).trans_le
      (euclideanMollifierNoiseTest_norm_le hmeas hr
        (div_nonneg hb (pow_nonneg hp.le 4)) hsupp hbnd 0)
  rw [he,noiseCost]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  field_simp
  ring

private theorem finite_product (t : Finset (Grid 4)) (Y : Grid 4 → Ω → ℂ)
    (hy : ∀ k, Y k ∈ chaos W) (hf : a.field = φ.sample W a.i.ε)
    (hc : a.i.ε * φ.radius < 1 / 2)
    (htwo : ∀ {Z : Ω → ℂ}, Z ∈ chaos W → Integrable (fun x => ‖Z x‖^2) (P : Measure Ω))
    (hprod : ∀ (v : RealTorusL2) {Z : Ω → ℂ}, Z ∈ chaos W →
      Integrable (fun x => W.evaluate v x ^ 2 * ‖Z x‖^2) (P : Measure Ω) ∧
      (∫ x, W.evaluate v x ^ 2 * ‖Z x‖^2 ∂(P : Measure Ω)) ≤
        6 * (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω)) * (∫ x, ‖Z x‖^2 ∂(P : Measure Ω))) :
    Stay.Second (P : Measure Ω) (fun x => a.X x (∑ k ∈ t, Y k x • torusOperatorMode 1 k))
      (noiseCost φ / a.i.ε^4 * ∑ k ∈ t, ∫ x, ‖Y k x‖^2 ∂(P : Measure Ω)) := by
  let G (y : UnitTorus) (x : Ω) := ∑ k ∈ t, torusOperatorModeFn 1 k y * Y k x
  let F (y : UnitTorus) (x : Ω) := ‖G y x‖^2
  let H (y : UnitTorus) (x : Ω) := ‖φ.sample W a.i.ε x y‖^2 * F y x
  let C := noiseCost φ / a.i.ε^4
  have hm : Measurable (Function.uncurry F) := by
    have hG : Measurable (Function.uncurry G) :=
      Finset.measurable_sum t fun k _ =>
        ((continuous_unitTorusOperatorModeFn k).measurable.comp measurable_fst).mul
          ((chaos_measurable W (hy k)).comp measurable_snd)
    exact hG.norm.pow_const 2
  have hH : Measurable (Function.uncurry H) := by
    have hEval : Continuous (fun z : C(UnitTorus, ℂ) × UnitTorus => z.1 z.2) := continuous_eval
    exact ((hEval.measurable.comp
      (((φ.measurable_sample W a.i.ε).comp measurable_snd).prodMk measurable_fst)).norm.pow_const 2).mul hm
  have he (x : Ω) : (∫ y, F y x) = ∑ k ∈ t, ‖Y k x‖^2 :=
    wave_energy t (fun k => Y k x)
  have hi : Integrable (Function.uncurry F)
      ((volume : Measure UnitTorus).prod (P : Measure Ω)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with x
      have hcont : Continuous (fun y => F y x) :=
        (continuous_finset_sum t (fun k _ =>
          (continuous_unitTorusOperatorModeFn k).mul continuous_const)).norm.pow 2
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · refine (integrable_finset_sum t (fun k _ => htwo (hy k))).congr ?_
      filter_upwards with x
      rw [← he x]
      exact integral_congr_ae (.of_forall fun y => (Real.norm_of_nonneg (sq_nonneg _)).symm)
  have hpoint (y : UnitTorus) :
      Integrable (H y) (P : Measure Ω) ∧
      (∫ x, H y x ∂(P : Measure Ω)) ≤ C * ∫ x, F y x ∂(P : Measure Ω) := by
    obtain ⟨v,hv,hv'⟩ := noise_point φ W a.i hc y
    have hgy : G y ∈ chaos W :=
      chaos_sum W t (fun k => torusOperatorModeFn 1 k y) Y (fun k _ => hy k)
    have hx : H y =ᵐ[(P : Measure Ω)] fun x => W.evaluate v x ^ 2 * ‖G y x‖^2 :=
      hv.mono fun x h => congrArg (· * F y x) h
    have hu := hprod v hgy
    exact ⟨hu.1.congr hx.symm,(integral_congr_ae hx).trans_le
      (hu.2.trans (mul_le_mul_of_nonneg_right hv' (integral_nonneg fun _ => sq_nonneg _)))⟩
  have hpos (y : UnitTorus) (x : Ω) : 0 ≤ H y x :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint : Integrable (Function.uncurry H)
      ((volume : Measure UnitTorus).prod (P : Measure Ω)) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr
      ⟨.of_forall fun y => (hpoint y).1,?_⟩
    refine (hi.integral_prod_left.const_mul C).mono'
      hH.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    change ‖∫ x, ‖H y x‖ ∂(P : Measure Ω)‖ ≤ C * ∫ x, F y x ∂(P : Measure Ω)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [fun x => Real.norm_of_nonneg (hpos y x)]
    exact (hpoint y).2
  have hnorm (x : Ω) :
      ‖a.X x (∑ k ∈ t, Y k x • torusOperatorMode 1 k)‖^2 = ∫ y, H y x := by
    rw [← complexL2_integral_norm_sq,Setup.X,hf]
    refine integral_congr_ae ?_
    filter_upwards [wave_ae t (fun k => Y k x),torusMultiplication_coe
      (φ.sample W a.i.ε x) (∑ k ∈ t, Y k x • torusOperatorMode 1 k)] with y h₁ h₂
    rw [h₂,h₁,norm_mul,mul_pow]
  constructor
  · simp_rw [hnorm]
    exact hint.integral_prod_right
  · simp_rw [hnorm]
    rw [← integral_integral_swap hint]
    refine (integral_mono hint.integral_prod_left (hi.integral_prod_left.const_mul C)
      (fun y => (hpoint y).2)).trans_eq ?_
    change (∫ y, C * ∫ x, F y x ∂(P : Measure Ω)) = _
    rw [integral_const_mul,integral_integral_swap hi]
    simp_rw [he]
    rw [integral_finset_sum t (fun k _ => htwo (hy k))]

theorem ClosedChaos.multiply_of_scalar {U : Ω → UnitTorusL2} {B : ℝ} (h : ClosedChaos W U)
    (hf : a.field = φ.sample W a.i.ε) (hc : a.i.ε * φ.radius < 1 / 2)
    (hb : Stay.Second (P : Measure Ω) U B)
    (htwo : ∀ {Z : Ω → ℂ}, Z ∈ chaos W → Integrable (fun x => ‖Z x‖^2) (P : Measure Ω))
    (hprod : ∀ (v : RealTorusL2) {Z : Ω → ℂ}, Z ∈ chaos W →
      Integrable (fun x => W.evaluate v x ^ 2 * ‖Z x‖^2) (P : Measure Ω) ∧
      (∫ x, W.evaluate v x ^ 2 * ‖Z x‖^2 ∂(P : Measure Ω)) ≤
        6 * (∫ x, W.evaluate v x ^ 2 ∂(P : Measure Ω)) * (∫ x, ‖Z x‖^2 ∂(P : Measure Ω))) :
    Stay.Second (P : Measure Ω) (fun x => a.X x (U x)) (noiseCost φ * B / a.i.ε^4) := by
  rw [mul_div_right_comm]
  exact h.transfer hb a.X (div_nonneg (noiseCost_nonneg φ) (pow_nonneg a.i.positive.le 4))
    (fun t Y hy => finite_product t Y hy hf hc htwo hprod)

end Critical.Trajectory.FirstContact.Outer
