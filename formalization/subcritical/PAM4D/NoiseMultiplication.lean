import PAM4D.NoiseParametrixBound
import PAM4D.TorusOperatorKernel

/-! Bounded multiplication by a continuous sample of periodic noise. -/

open Filter MeasureTheory
open scoped ContinuousMap ENNReal

noncomputable section

namespace PAM4D

section Multiplication

variable {L : ℝ} [Fact (0 < L)]

abbrev PhysicalTorusOperator (L : ℝ) [Fact (0 < L)] :=
  PhysicalTorusL2 L →L[ℂ] PhysicalTorusL2 L

private theorem torusPointwiseMul_memLp (f : C(PAMTorus L, ℂ)) (u : PhysicalTorusL2 L) :
    MemLp (fun x => f x * u x) 2 (volume : Measure (PAMTorus L)) := by
  refine (Lp.memLp u).of_le_mul (c := ‖f‖) (f.continuous.measurable.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u)) (.of_forall fun x => ?_)
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _))

private def torusPointwiseMul (f : C(PAMTorus L, ℂ)) (u : PhysicalTorusL2 L) :
    PhysicalTorusL2 L := (torusPointwiseMul_memLp f u).toLp _

private theorem torusPointwiseMul_coe (f : C(PAMTorus L, ℂ)) (u : PhysicalTorusL2 L) :
    ⇑(torusPointwiseMul f u) =ᵐ[volume] fun x => f x * u x := MemLp.coeFn_toLp _

private theorem torusPointwiseMul_norm_le (f : C(PAMTorus L, ℂ)) (u : PhysicalTorusL2 L) :
    ‖torusPointwiseMul f u‖ ≤ ‖f‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [torusPointwiseMul_coe f u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (norm_nonneg _)

private def torusPointwiseMulLinear (f : C(PAMTorus L, ℂ)) : PhysicalTorusL2 L →ₗ[ℂ] PhysicalTorusL2 L where
  toFun := torusPointwiseMul f
  map_add' u v := by
    apply Lp.ext
    filter_upwards [torusPointwiseMul_coe f (u + v), torusPointwiseMul_coe f u, torusPointwiseMul_coe f v,
      Lp.coeFn_add u v, Lp.coeFn_add (torusPointwiseMul f u) (torusPointwiseMul f v)]
      with x huv hu hv hUV hSum
    change (torusPointwiseMul f (u + v)) x = (torusPointwiseMul f u + torusPointwiseMul f v) x
    rw [huv, hSum, hUV, Pi.add_apply, Pi.add_apply, hu, hv, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [torusPointwiseMul_coe f (c • u), torusPointwiseMul_coe f u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (torusPointwiseMul f u)] with x hcu hu hC hSmul
    change (torusPointwiseMul f (c • u)) x = (c • torusPointwiseMul f u) x
    rw [hcu, hSmul, hC, Pi.smul_apply, Pi.smul_apply, hu, smul_eq_mul, smul_eq_mul]
    ring

/-- Pointwise multiplication by a continuous periodic function on the
physical complex L² torus. -/
def torusMultiplication (f : C(PAMTorus L, ℂ)) : PhysicalTorusOperator L :=
  (torusPointwiseMulLinear f).mkContinuous ‖f‖ (torusPointwiseMul_norm_le f)

theorem torusMultiplication_coe (f : C(PAMTorus L, ℂ)) (u : PhysicalTorusL2 L) :
    ⇑(torusMultiplication f u) =ᵐ[volume] fun x => f x * u x :=
  torusPointwiseMul_coe f u

theorem torusMultiplication_norm_le (f : C(PAMTorus L, ℂ)) :
    ‖torusMultiplication f‖ ≤ ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private def torusMultiplicationLinearMap :
    C(PAMTorus L, ℂ) →ₗ[ℂ] PhysicalTorusOperator L where
  toFun := torusMultiplication
  map_add' f g := by
    ext u : 1
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (f + g) u, torusMultiplication_coe f u, torusMultiplication_coe g u,
      Lp.coeFn_add (torusMultiplication f u) (torusMultiplication g u)] with x hfg hf hg hSum
    change torusMultiplication (f + g) u x =
      (torusMultiplication f u + torusMultiplication g u) x
    rw [hfg, hSum, Pi.add_apply, hf, hg, ContinuousMap.add_apply, add_mul]
  map_smul' c f := by
    ext u : 1
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (c • f) u, torusMultiplication_coe f u,
      Lp.coeFn_smul c (torusMultiplication f u)] with x hcf hf hSmul
    change torusMultiplication (c • f) u x = (c • torusMultiplication f u) x
    rw [hcf, hSmul, Pi.smul_apply, hf, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- Continuous samples map contractively and complex-linearly to the
bounded L² operators used in the numerical parametrix. -/
def torusMultiplicationCLM : C(PAMTorus L, ℂ) →L[ℂ] PhysicalTorusOperator L :=
  torusMultiplicationLinearMap.mkContinuous 1 (fun f => by simpa only [one_mul] using torusMultiplication_norm_le f)

theorem torusMultiplicationCLM_apply (f : C(PAMTorus L, ℂ)) :
    torusMultiplicationCLM f = torusMultiplication f := rfl

theorem torusMultiplicationCLM_norm_le :
    ‖(torusMultiplicationCLM : C(PAMTorus L, ℂ) →L[ℂ] PhysicalTorusOperator L)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The scaled noise insertion in the physical resolvent. -/
def torusScaledNoiseOperator (g : ℂ) (f : C(PAMTorus L, ℂ)) : PhysicalTorusOperator L :=
  g • torusMultiplicationCLM f

theorem torusScaledNoiseOperator_coe (g : ℂ) (f : C(PAMTorus L, ℂ)) (u : PhysicalTorusL2 L) :
    ⇑(torusScaledNoiseOperator g f u) =ᵐ[volume] fun x => g * f x * u x := by
  filter_upwards [torusMultiplication_coe f u, Lp.coeFn_smul g (torusMultiplication f u)] with x hMul hSmul
  change (g • torusMultiplication f u) x = g * f x * u x
  rw [hSmul, Pi.smul_apply, hMul, smul_eq_mul, mul_assoc]

theorem torusScaledNoiseOperator_norm_le (g : ℂ) (f : C(PAMTorus L, ℂ)) :
    ‖torusScaledNoiseOperator g f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [torusScaledNoiseOperator, torusMultiplicationCLM_apply]
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (torusMultiplication_norm_le f) (norm_nonneg _))

theorem continuous_torusScaledNoiseOperator (g : ℂ) :
    Continuous (torusScaledNoiseOperator (L := L) g) :=
  continuous_const.smul torusMultiplicationCLM.continuous

/-- Constant potentials act as scalar multiples of the identity on the
same physical operator space. -/
theorem torusMultiplication_const (c : ℂ) :
    torusMultiplication (ContinuousMap.const (PAMTorus L) c) =
      c • ContinuousLinearMap.id ℂ (PhysicalTorusL2 L) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (ContinuousMap.const (PAMTorus L) c) u,
    Lp.coeFn_smul c u] with x h₁ h₂
  change torusMultiplication (ContinuousMap.const (PAMTorus L) c) u x = (c • u) x
  rw [h₁, h₂, ContinuousMap.const_apply, Pi.smul_apply, smul_eq_mul]

theorem physicalTorusScalarOperator_norm_le (c : ℂ) :
    ‖c • ContinuousLinearMap.id ℂ (PhysicalTorusL2 L)‖ ≤ ‖c‖ :=
  (ContinuousLinearMap.opNorm_smul_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)

end Multiplication

section Moments

variable {L : ℝ} [Fact (0 < L)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem torusScaledNoiseOperator_stronglyMeasurable (g : ℂ)
    {A : Ω → C(PAMTorus L, ℂ)} (hA : StronglyMeasurable A) :
    StronglyMeasurable (fun ω => torusScaledNoiseOperator g (A ω)) :=
  (continuous_torusScaledNoiseOperator g).comp_stronglyMeasurable hA

theorem torusScaledNoiseOperator_memLp (g : ℂ)
    {A : Ω → C(PAMTorus L, ℂ)} (hA : MemLp A 2 P) :
    MemLp (fun ω => torusScaledNoiseOperator g (A ω)) 2 P :=
  hA.of_le_mul (c := ‖g‖) ((continuous_torusScaledNoiseOperator g).comp_aestronglyMeasurable hA.1)
    (.of_forall fun ω => torusScaledNoiseOperator_norm_le g (A ω))

theorem torusScaledNoiseOperator_L2_le (g : ℂ)
    {A : Ω → C(PAMTorus L, ℂ)} (hA : MemLp A 2 P) :
    Real.sqrt (∫ ω, ‖torusScaledNoiseOperator g (A ω)‖ ^ 2 ∂P) ≤
      ‖g‖ * Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂P) := by
  have hAi := (memLp_two_iff_integrable_sq_norm hA.1).mp hA
  have hG := torusScaledNoiseOperator_memLp g hA
  have hGi := (memLp_two_iff_integrable_sq_norm hG.1).mp hG
  have hBound (ω : Ω) : ‖torusScaledNoiseOperator g (A ω)‖ ^ 2 ≤ ‖g‖ ^ 2 * ‖A ω‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (torusScaledNoiseOperator_norm_le g (A ω)) 2
  have hIneq := integral_mono hGi (hAi.const_mul (‖g‖ ^ 2)) hBound
  rw [integral_const_mul] at hIneq
  exact (Real.sqrt_le_sqrt hIneq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

/-- The operator-level bound for the actual scaled physical mollification. -/
theorem physicalPeriodicScaledNoiseOperator_L2_bound [IsProbabilityMeasure P]
    {ε R B K : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hR : 0 ≤ R) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K) (hClear : ε * (2 * (R + 3)) < 1)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : Coordinates 4 → ℝ} (hφ : Measurable φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hB : ∀ z, |φ z| ≤ B) (hK : ∀ z w, |φ z - φ w| ≤ K * dist z w)
    (ξ : PAMTorus L → Ω → ℝ) (hξm : ∀ z, Measurable (ξ z))
    (hξc : ∀ ω, Continuous (fun z => ξ z ω))
    (hξ : let hm := realMollifierDilation4_measurable ε hφ
      let hs := realMollifierDilation4_support hε hSupport
      let hb := realMollifierDilation4_abs_bound hε hB
      let hr : 0 ≤ ε * R := mul_nonneg hε.le hR
      ∀ z, ξ z =ᵐ[P] W.evaluate (mollifierNoiseTest (torusRealMollifier_measurable hL hr hm hs)
        (torusRealMollifier_abs_le hL hr hs hb) z)) (g : ℂ) :
    let M (ω : Ω) := torusScaledNoiseOperator g (torusNoiseSupSample ξ hξc ω)
    MemLp M 2 P ∧ Real.sqrt (∫ ω, ‖M ω‖ ^ 2 ∂P) ≤
      ‖g‖ * (physicalPeriodicNoiseL2Constant R B K * L / ε ^ 3) := by
  obtain ⟨hA, hNorm⟩ := physicalPeriodicNoise_L2_sup_bound hL hε hε₁ hR hB₀ hK₀ hClear
    W hφ hSupport hB hK ξ hξm hξc hξ
  exact ⟨torusScaledNoiseOperator_memLp g hA,
    (torusScaledNoiseOperator_L2_le g hA).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))⟩

end Moments

end PAM4D
