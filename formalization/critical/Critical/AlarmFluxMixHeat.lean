import Critical.AlarmFluxMeanTail
import FixedMass.PhysicalMarkedPointResmoothing

/-! Uniform heat propagation for a marked first absolute moment.
The source contributes one power of the squared current radius.
Interpolating with deterministic decay preserves the outer scale. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixHeatInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance AlarmFluxMixHeatInstTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance AlarmFluxMixHeatInstIsPr : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


variable {H b w A t : ℝ}

def heatPoint (x : ℝ) (p l : UnitTorus) : UnitTorusOperator →L[ℝ] ℝ :=
  (Real.exp x)^4 • Flux.pair (Force.H x p) (Force.H x l)

theorem heatPoint_eq (x : ℝ) (p l : UnitTorus) (T : UnitTorusOperator) :
    heatPoint x p l T = (Real.exp x)^4 * raw (Force.eighth x) T (p,l) := rfl

theorem heatPoint_alt (x : ℝ) (p l : UnitTorus) (T : UnitTorusOperator) :
    heatPoint x p l T = (Real.exp x)^4 * (physicalHeatSmoothedKernel
      (mul_pos (by norm_num : (0:ℝ)<1/8) (sq_pos_of_pos (Real.exp_pos x))) T (p,l)).re := by
  rw [← physicalHeatSmoothedKernel_congr_time (Force.eighth x) _
    (show radiusTime x/8 = 1/8*(Real.exp x)^2 by unfold radiusTime; ring)]
  rfl

theorem source_abs (hw : 0 < w) (_hb : 0 < b) (hH : 0 ≤ H) (ha : 0 ≤ A)
    (ht : 0 < t) (hV : ∀ f, Measurable (fun z => V z f))
    (p l : UnitTorus)
    (hd : ∀ z, |((w^2)⁻¹ • raw ht (V z)) (p,l)| ≤ H*w⁻¹^6*edge b w p l)
    (hs : (∫ z, |envelopeAt (fun z => (w^2)⁻¹ • raw ht (V z)) id w p l z| ∂μ) ≤ A) :
    let F (z) := |w^4*(physicalHeatSmoothedKernel ht (V z) (p,l)).re|
    Integrable F μ ∧ (∫ z, F z ∂μ) ≤ (Real.sqrt H * Real.sqrt A) *
      Real.exp (-(b/2)*(dist p l/w)) := by
  intro F
  have hm : Measurable F :=
    ((Complex.continuous_re.measurable.comp ((measurable_physicalHeatKernelField ht V hV).comp
      (measurable_const.prodMk measurable_id))).const_mul _).abs
  have h₁ (z) : F z ≤ H*edge b w p l := by
    have hc := hd z
    change |(w^2)⁻¹ * (physicalHeatSmoothedKernel ht (V z) (p,l)).re| ≤ _ at hc
    have he := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ w^6)
    rw [abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹),← mul_assoc,
      show w^6*(w^2)⁻¹ = w^4 by field_simp; ring,show w^6 * (H * w⁻¹^6 * edge b w p l) =
        H * edge b w p l by field_simp] at he
    unfold F
    rwa [abs_mul,abs_of_pos (by positivity : 0 < w^4)]
  have hi : Integrable F μ := (integrable_const _).mono' hm.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact h₁ z)
  have he (z) : |envelopeAt (fun z => (w^2)⁻¹ • raw ht (V z)) id w p l z| =
      (1+dist p l/w)^16*F z := by
    change |w^6*(1+dist p l/w)^16*((w^2)⁻¹*(physicalHeatSmoothedKernel ht (V z) (p,l)).re)| = _
    unfold F
    rw [← abs_of_nonneg (by positivity : 0 ≤ (1+dist p l/w)^16),← abs_mul]
    rw [abs_of_pos (by positivity : 0 < (1+dist p l/w)^16)]
    congr 1
    rw [mul_comm (w^6),mul_assoc,← mul_assoc (w^6),show w^6*(w^2)⁻¹ = w^4 by field_simp; ring]
  simp_rw [he] at hs
  rw [integral_const_mul] at hs
  have hp : 0 ≤ ∫ z, F z ∂μ := integral_nonneg (fun _ => abs_nonneg _)
  have h₂ : (∫ z, F z ∂μ) ≤ A := (le_mul_of_one_le_left hp
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity : 0 ≤ dist p l/w)))).trans hs
  have h₃ := (integral_mono hi (integrable_const _) h₁)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at h₃
  refine ⟨hi,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hH,Real.sq_sqrt ha,← Real.exp_nat_mul,
    show (2:ℕ)*(-(b/2)*(dist p l/w)) = -b*(dist p l/w) by push_cast; ring]
  exact ((sq _).le.trans (mul_le_mul h₃ h₂ hp (hp.trans h₃))).trans_eq
    (by unfold edge; ring)

theorem resmooth (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {x y A : ℝ}, x ≤ y → Real.exp y ≤ 1/2 → 0 ≤ A →
      (∀ f, Measurable (fun z => V z f)) →
      let K := fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (V z)
      (∀ z p l, |K z (p,l)| ≤ H*(Real.exp x)⁻¹^6*edge b (Real.exp x) p l) →
      (∀ p l, (∫ z, |envelopeAt K id (Real.exp x) p l z| ∂μ) ≤ A) →
      ∀ p l, (∫ z, |heatPoint y p l (V z)| ∂μ) ≤ C * Real.sqrt A := by
  obtain ⟨C,hC,h⟩ := exists_integral_abs_physicalHeatSmoothedKernel_markedScale_resmooth_pow_le
    (by norm_num : (0:ℝ)<1/8) (by norm_num) (half_pos hb)
  refine ⟨C * Real.sqrt H,by positivity,?_⟩
  intro Z _ μ _ V x y A hxy hy ha hm K hK hs p l
  have hd := h μ (Real.exp_pos y) (Real.exp_pos x) (Real.exp_le_exp.mpr hxy) hy V hm
    (show 0 ≤ Real.sqrt H * Real.sqrt A by positivity) (show 0 < (1:ℕ) by decide)
  have ht (u v) := source_abs (V := V) (Real.exp_pos x) hb hH ha (Force.eighth x) hm u v
    (fun z => hK z u v) (hs u v)
  have hh := hd (by
    intro u v
    simp only [pow_one]
    simp_rw [← physicalHeatSmoothedKernel_congr_time (Force.eighth x)
      (mul_pos (by norm_num : (0:ℝ)<1/8) (sq_pos_of_pos (Real.exp_pos x)))
      (by unfold radiusTime; ring)]
    exact ht u v) p l
  simp_rw [heatPoint_alt]
  rw [mul_assoc]
  simpa only [pow_one] using hh.2

end Critical.Shield.Alarm.OffBall.Source.Mark

