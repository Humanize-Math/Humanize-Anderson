import FixedMass.PhysicalInitialMeanShape
import FixedMass.OrdinaryCumulantFlow

/-! The exact mean of the clamped initial multiplier as a form on all
physical L² pairs, including cutoff heat probes. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
theorem ScreeningPotentialSection.integral_kernelPair_eq_scalar {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ScreeningPotentialSection Ω) (b : ℝ)
    (hMean : ∀ z, (∫ ω,U.value (ω,z) ∂P) = b) (f g : UnitTorusL2) :
    (∫ ω,kernelPair (U.operator ω) f g ∂P) = (b:ℂ)*⟪f,g⟫_ℂ := by
  let ν : Measure UnitTorus := volume
  let w (z : UnitTorus) := (starRingEnd ℂ) (f z)*g z
  have hwM : Measurable w := (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable f).measurable).mul
    (Lp.stronglyMeasurable g).measurable
  have hwI : Integrable w ν := by
    refine ((Lp.memLp f).norm.integrable_mul (Lp.memLp g).norm).mono' hwM.aestronglyMeasurable
      (.of_forall fun z => ?_)
    dsimp only [w]
    rw [norm_mul,Complex.norm_conj]
    exact le_rfl
  let F (z : Ω × UnitTorus) := w z.2*(U.value z:ℂ)
  have hFM : Measurable F := (hwM.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp U.measurable_value)
  have hWI : Integrable (fun z : Ω × UnitTorus => ‖w z.2‖) (P.prod ν) := by
    simpa only [one_mul] using (integrable_const (1:ℝ)).mul_prod hwI.norm
  have hFI : Integrable F (P.prod ν) := (hWI.const_mul U.bound).mono' hFM.aestronglyMeasurable
    (.of_forall fun z => by
      change ‖w z.2*(U.value z:ℂ)‖ ≤ U.bound*‖w z.2‖
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (‖w z.2‖)]
      exact mul_le_mul_of_nonneg_right (U.abs_le_bound z) (norm_nonneg _))
  have hForm (ω : Ω) : kernelPair (U.operator ω) f g = ∫ z,F (ω,z) ∂ν := by
    unfold kernelPair
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [U.operator_coe ω g] with z hz
    rw [hz,RCLike.inner_apply]
    dsimp only [F,w]
    ring
  have hFMean (z : UnitTorus) : (∫ ω,F (ω,z) ∂P) = (b:ℂ)*w z := by
    change (∫ ω,w z*(U.value (ω,z):ℂ) ∂P) = _
    rw [integral_const_mul,integral_complex_ofReal,hMean,mul_comm]
  calc
    _ = ∫ ω,∫ z,F (ω,z) ∂ν ∂P := integral_congr_ae (.of_forall hForm)
    _ = ∫ z,∫ ω,F (ω,z) ∂P ∂ν := integral_integral_swap hFI
    _ = ∫ z,(b:ℂ)*w z ∂ν := integral_congr_ae (.of_forall hFMean)
    _ = _ := by
      rw [integral_const_mul,L2.inner_def]
      congr 1
      apply integral_congr_ae
      exact .of_forall fun z => by
        change (starRingEnd ℂ) (f z)*g z = ⟪f z,g z⟫_ℂ
        rw [RCLike.inner_apply,mul_comm]

theorem integral_clampedScreeningInitial_kernelPair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C : ℝ) (f g : UnitTorusL2) :
    let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    (∫ ω,kernelPair (U.operator ω) f g ∂P) = (-C:ℝ)*⟪f,g⟫_ℂ := by
  intro U
  apply U.integral_kernelPair_eq_scalar P (-C) _ f g
  intro z
  let Y (ω : Ω) := initialClampedValue φ W B strength ε ω z
  have hMeas : Measurable Y := (measurable_initialClampedValue φ W B strength ε).comp
    (show Measurable (fun ω : Ω => (ω,z)) from measurable_id.prodMk measurable_const)
  have hY : Integrable Y P := (integrable_const (B/ε^2)).mono' hMeas.aestronglyMeasurable (.of_forall fun ω =>
    by rw [Real.norm_eq_abs]; exact initialClampedValue_abs_le φ W hB strength ε ω z)
  change (∫ ω,Y ω-C ∂P) = -C
  rw [integral_sub hY (integrable_const C),show (∫ ω,Y ω ∂P)=0 from integral_initialClampedValue φ W hB strength hε z]
  simp

end FixedMass
