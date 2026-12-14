import FixedMass.PhysicalInitialSlotExpansion
import FixedMass.OrdinaryCumulantFlow

/-! Improvement of the microscopic near-field cumulants by one factor
of the coupling. The comparison uses the unmodified linear field driven
by the same white noise. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem UnitTorusMollifier.exists_initialCumulant_near_error_le (φ : UnitTorusMollifier)
    {m δ α c B S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (hS : 0 ≤ S) (I : Type) [Fintype I] (hI : 2 ≤ Fintype.card I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*(coupling strength ε)^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      ∀ x y : I → UnitTorus,
      let r := c*ε
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let U := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x i,y i)
      let Y (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht
        (torusMultiplication (rawPotential strength ε (φ.sample W ε ω))) (x i,y i)
      ‖uvOrderedCumulant P X-uvOrderedCumulant P Y‖ ≤
        C * (r⁻¹^6)^(Fintype.card I) * (coupling strength ε)^(Fintype.card I+1) := by
  obtain ⟨Q,γ,hQ,hγ,hQuad⟩ := φ.exists_initialEffectiveQuadraticKernel_eLpNorm hm hδ hδsmall hα hc
  obtain ⟨T,hT,hClip⟩ := φ.exists_initialClippingKernel_eLpNorm hB hα hc
  obtain ⟨G,hG,hGauss⟩ := exists_eLpNorm_rescaled_heat_microscopicNoise_le
  obtain ⟨D,γ',hD,hγ',hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm
    (show 0 < 3*δ by positivity) hα
  let k := Fintype.card I
  let A := G*Real.sqrt (2*k)*α⁻¹^3
  let J := (Q*(1+S)^2+T)*k
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  let C := (Fintype.card (I → Bool) : ℝ)*(cumulantWeightSum I*(J*(A+J)^(k-1)))
  have hWeight := cumulantWeightSum_nonneg I
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro Ω _ P _ W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime x y r ht U K X Y
  have hr : 0 < r := mul_pos hc hε
  let t := α*r^2
  have hTime₂ : 2*t ≤ 1 := by
    change 2*(α*(c*ε)^2) ≤ 1
    linarith only [hTime]
  have ht₁ : t ≤ 1 := by linarith only [hTime₂]
  let g := coupling strength ε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hI
  let V (ω : Ω) := effectivePotential K (U.operator ω)
  let a (i : I) : ℂ := -(counterterm : ℂ)*(compactTorusHeat4 1 (t+t) (x i-y i) : ℂ)
  let q (i : I) (ω : Ω) := X i ω - physicalHeatSmoothedKernel ht (U.operator ω) (x i,y i)
  let clip (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht
    (torusMultiplication (clampedPotential B strength ε (φ.sample W ε ω) -
      rawPotential strength ε (φ.sample W ε ω))) (x i,y i)
  have hRaw (i : I) (ω : Ω) : (Y i ω).re = (physicalHeatSmoothedKernel ht
      (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x i,y i)).re := by
    dsimp only [Y,g]
    rw [φ.rawPotential_sample_eq_smul W strength ε ω]
  have hReal (i : I) (ω : Ω) : ((Y i ω).re : ℂ) = Y i ω :=
    physicalHeatSmoothedKernel_rawPotential_re_eq ht strength ε (φ.sample W ε ω) (x i) (y i)
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hX (i : I) : Measurable (X i) :=
    measurable_kernelPair hV (physicalHeatVector ht (x i)) (physicalHeatVector ht (y i))
  have hY (i : I) : Measurable (Y i) := by
    have hScalar : Continuous (fun v : C(UnitTorus, ℂ) ↦ (g : ℂ) • v) :=
      continuous_const.smul continuous_id
    have hM : Measurable (fun ω ↦ torusMultiplication ((g : ℂ) • φ.sample W ε ω)) :=
      (torusMultiplicationCLM.continuous.measurable.comp hScalar.measurable).comp (φ.measurable_sample W ε)
    have hApply (f : UnitTorusL2) : Measurable (fun ω ↦ torusMultiplication ((g : ℂ) • φ.sample W ε ω) f) := by
      have hEval : Continuous (fun A : UnitTorusOperator ↦ A f) :=
        (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous
      change Measurable ((fun A : UnitTorusOperator ↦ A f) ∘
        (fun ω ↦ torusMultiplication ((g : ℂ) • φ.sample W ε ω)))
      exact hEval.measurable.comp hM
    have heq : Y i = fun ω ↦ physicalHeatSmoothedKernel ht
        (torusMultiplication ((g : ℂ) • φ.sample W ε ω)) (x i,y i) := by
      funext ω
      exact congrArg (fun v : C(UnitTorus, ℂ) ↦ physicalHeatSmoothedKernel ht (torusMultiplication v) (x i,y i))
        (φ.rawPotential_sample_eq_smul W strength ε ω)
    rw [heq]
    exact measurable_kernelPair hApply (physicalHeatVector ht (x i)) (physicalHeatVector ht (y i))
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hXB (i : I) : MemLp (X i) k P := by
    refine MemLp.of_bound (hX i).aestronglyMeasurable (D*r⁻¹^6) (.of_forall fun ω ↦ ?_)
    refine (hDecay hr hr₁ hπ hTime U ω (hGap ω) (x i) (y i)).trans ?_
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ'.le)
        (div_nonneg dist_nonneg hr.le)))
  have hYLp (i : I) : eLpNorm (Y i) k P ≤ ENNReal.ofReal (A*r⁻¹^6*g) := by
    have h := hGauss W φ hε ht ht₁ g (x i) (y i) k
    simp_rw [← hRaw i] at h
    have hNorm : eLpNorm (Y i) k P = eLpNorm (fun ω ↦ (Y i ω).re) k P := by
      refine eLpNorm_congr_norm_ae (.of_forall fun ω ↦ ?_)
      exact (congrArg (fun z : ℂ ↦ ‖z‖) (hReal i ω)).symm.trans (Complex.norm_real _)
    have hScale : (fun ω ↦ t^3*(Y i ω).re) = (t^3 : ℝ) • (fun ω ↦ (Y i ω).re) := rfl
    change eLpNorm (fun ω ↦ t^3*(Y i ω).re) k P ≤ _ at h
    rw [hScale,eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_of_nonneg (pow_nonneg ht.le 3)] at h
    have hExp : Real.exp (-(dist (x i) (y i)^2)/(32*t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have h' := (mul_le_mul_left' h (ENNReal.ofReal (t⁻¹^3))).trans
      (mul_le_mul_left' (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (by positivity : 0 ≤ G*Real.sqrt (2*k) * |g|) hExp)) _)
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),
      ← mul_pow,inv_mul_cancel₀ ht.ne',one_pow,ENNReal.ofReal_one,one_mul] at h'
    rw [hNorm]
    refine h'.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity),abs_of_nonneg hg.le]
    congr 1
    dsimp only [A,t]
    rw [mul_inv,mul_pow,← inv_pow,← pow_mul]
    ring
  have hError (i : I) : eLpNorm (fun ω ↦ X i ω-a i-Y i ω) k P ≤ ENNReal.ofReal (J*r⁻¹^6*g^2) := by
    have hSlot (ω : Ω) : X i ω-a i-Y i ω = q i ω + clip i ω := by
      have h := physicalInitialKernel_sub_raw_eq_quadratic_add_clipping_sub_counterterm ht B strength ε
        counterterm (φ.sample W ε ω) (V ω) (x i) (y i)
      have hU : U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) :=
        clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω
      dsimp only [a,q,clip,X,Y]
      rw [hU]
      linear_combination h
    have hq := hQuad W hB.le hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime₂ (x i) (y i) k hk
    change eLpNorm (q i) k P ≤ _ at hq
    have hc' := hClip W hε hε₁ hStrength hClear hr₁ hTime₂ (x i) (y i) k hk
    change eLpNorm (clip i) k P ≤ _ at hc'
    have hUm (f : UnitTorusL2) : Measurable (fun ω ↦ U.operator ω f) := U.operator_measurable f
    have hqm : Measurable (q i) := (hX i).sub
      (measurable_kernelPair hUm (physicalHeatVector ht (x i)) (physicalHeatVector ht (y i)))
    have hClipm : Measurable (clip i) := by
      have heq : clip i = fun ω ↦ X i ω-a i-Y i ω-q i ω := funext fun ω ↦ by
        linear_combination -(hSlot ω)
      rw [heq]
      exact (((hX i).sub_const _).sub (hY i)).sub hqm
    have hSmall' : g+r^2 * |counterterm| ≤ (1+S)*g := by
      have hSg := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg.le hg₁) hS
      calc
        _ ≤ g+S*g^2 := add_le_add_left hSmall g
        _ ≤ g+S*g := add_le_add_left (by simpa only [pow_two] using hSg) g
        _ = _ := by ring
    have hqB : eLpNorm (q i) k P ≤ ENNReal.ofReal (Q*(1+S)^2*r⁻¹^6*g^2*k) := by
      refine hq.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ Q*r⁻¹^6*((1+S)*g)^2*k :=
          mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ.le (div_nonneg dist_nonneg hr.le)))) |>.trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hSmall' 2) (by positivity)) (Nat.cast_nonneg _))
        _ = _ := by ring
    have hcB : eLpNorm (clip i) k P ≤ ENNReal.ofReal (T*r⁻¹^6*g^2*k) := hc'.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (div_nonneg dist_nonneg hr.le))))))
    have hp₁ : 1 ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
    have hEq : (fun ω ↦ X i ω-a i-Y i ω) = q i + clip i := funext hSlot
    rw [hEq]
    refine ((eLpNorm_add_le hqm.aestronglyMeasurable hClipm.aestronglyMeasurable hp₁).trans (add_le_add hqB hcB)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [J]
    ring
  have hδA : J*r⁻¹^6*g^2 ≤ (A+J)*r⁻¹^6*g := by
    calc
      _ ≤ J*r⁻¹^6*g := mul_le_mul_of_nonneg_left
        (by simpa only [pow_two] using mul_le_of_le_one_right hg.le hg₁) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA) (by positivity)) hg.le
  refine (norm_uvOrderedCumulant_sub_le_of_shifted_slotLpError X Y a hI hX hY hXB
    (by positivity) hδA (fun i ↦ (hYLp i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ) (by positivity)) hg.le)))
    hError).trans_eq ?_
  change _ = C*(r⁻¹^6)^k*g^(k+1)
  have hrPow : r⁻¹^6*(r⁻¹^6)^(k-1) = (r⁻¹^6)^k := by
    rw [← pow_succ',show k-1+1 = k by omega]
  have hgPow : g^2*g^(k-1) = g^(k+1) := by rw [← pow_add,show 2+(k-1)=k+1 by omega]
  calc
    _ = C*(r⁻¹^6*(r⁻¹^6)^(k-1))*(g^2*g^(k-1)) := by
      dsimp only [C]
      rw [mul_pow,mul_pow]
      ring
    _ = _ := by rw [hrPow,hgPow]

end FixedMass
