import FixedMass.PhysicalInitialHigherCumulants
import FixedMass.PhysicalMixedRelativeDecay
import FixedMass.PhysicalPureNoiseCovarianceMass
import FixedMass.PhysicalCoarseCovarianceMass

/-! The leading microscopic ordinary covariance mass and its
higher-order initialization error. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2400000 in
theorem UnitTorusMollifier.exists_initialVariance_error_le (φ : UnitTorusMollifier)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hc : 0 < c) (hB : 0 < B) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {ε strength counterterm : ℝ}
      (hε : 0 < ε), ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ S*(coupling strength ε)^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      let r := c*ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let μ := physicalScreeningProductLaw P (logCutoff ε) q
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let X p := kernelPair (V p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      let g := coupling strength ε
      ‖physicalTestedCovariance μ X X-(g : ℂ)^2‖ ≤ C*(1-Real.log g)^20*g^3 := by
  have hPad₀ : 0 ≤ φ.radius/c := div_nonneg φ.radius_nonneg hc.le
  have hδ₃ : 0 < 3*δ := by positivity
  let e := coarseCovarianceOrder
  obtain ⟨D,γ,hD,hγ,hDecay⟩ := exists_physicalRelativeMixedCumulant_global_decay
    (P := P) hm hδ₃ hα hα₁ hPad₀ (by simp) e
  obtain ⟨M,hM,hNear⟩ := φ.exists_initialCumulant_near_error_le hm hδ hδsmall hα hc hB hS (Fin 2) (by simp)
  obtain ⟨A,hA,hInt⟩ := exists_ordinaryCumulantNorm_le_of_near_far hγ 2 3 (by decide)
  refine ⟨A*(M+2*D),by positivity,?_⟩
  intro W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime r q U μ K V X g
  have hr : 0 < r := mul_pos hc hε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let L := logCutoff ε
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let U₀ := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let V₀ (ω : Ω) := effectivePotential K (U₀.operator ω)
  let Z₀ (ω : Ω) := torusMultiplication (rawPotential strength ε (φ.sample W ε ω))
  let Z (p : Ω × (Fin 0 → UnitTorusCandidate)) := Z₀ p.1
  let mix := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB.le strength ε counterterm q
  let χ (v : Bool) := physicalMixedSlotChoice (fun _ : Fin 2 ↦ v)
  let FV := physicalRelativeCumulant μ ht (mix ∘ χ false) e
  let FZ := physicalRelativeCumulant μ ht (mix ∘ χ true) e
  let F (z : Fin 3 → UnitTorus) := FV z-FZ z
  have hMixV : (mix ∘ χ false) = fun _ : Fin 2 ↦ V := by
    funext i p
    rfl
  have hMixZ : (mix ∘ χ true) = fun _ : Fin 2 ↦ Z := by
    funext i p
    change torusMultiplication ((g : ℂ) • φ.sample W ε p.1) = torusMultiplication (rawPotential strength ε (φ.sample W ε p.1))
    rw [φ.rawPotential_sample_eq_smul W strength ε p.1]
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U₀.operator ω) := by
    rw [show U₀.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hGap : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr (3*δ) (U.operator p) := .of_forall fun p ↦ by
    rw [show U.operator p = U₀.operator p.1 from physicalScreeningOnProduct_empty_operator hm U₀ q p]
    exact hGap₀ p.1
  have hReach : screeningScheduleInputReach q + ε*φ.radius ≤ (φ.radius/c)*r := by
    rw [show screeningScheduleInputReach q = 0 by simp [screeningScheduleInputReach],zero_add]
    exact le_of_eq (by dsimp only [r]; field_simp [hc.ne']; ring)
  have hFMeas (v : Bool) : Measurable (physicalRelativeCumulant μ ht (mix ∘ χ v) e) :=
    measurable_physicalRelativeCumulant μ ht (mix ∘ χ v) e fun i f ↦
      measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hB.le strength ε counterterm q (χ v i) f
  have hZApply (f : UnitTorusL2) : Measurable (fun ω ↦ Z₀ ω f) := by
    let b (ω : Ω) : Ω × (Fin 0 → UnitTorusCandidate) := (ω,Fin.elim0)
    have hb : Measurable b := measurable_id.prodMk measurable_const
    have h := (measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hB.le strength ε counterterm q
      (χ true 0) f).comp hb
    have hEq : (fun p ↦ mix (χ true 0) p f) ∘ b = fun ω ↦ Z₀ ω f := by
      funext ω
      exact congrArg (fun A : UnitTorusOperator ↦ A f) (congrFun (congrFun hMixZ (0 : Fin 2)) (b ω))
    rwa [hEq] at h
  have hNear' (z : Fin 3 → UnitTorus) : ‖F z‖ ≤ (M*g^3)/(r^6)^2 := by
    let a := Fin.cons 0 z ∘ e
    let A (i : Fin 2) (ω : Ω) := physicalHeatSmoothedKernel ht (V₀ ω) (a (i,false),a (i,true))
    let C (i : Fin 2) (ω : Ω) := physicalHeatSmoothedKernel ht (Z₀ ω) (a (i,false),a (i,true))
    have hV : FV z = uvOrderedCumulant P A := by
      change physicalRelativeCumulant μ ht (mix ∘ χ false) e z = _
      rw [hMixV]
      exact physicalRelativeCumulant_empty_schedule_eq hm hr ht U₀ L q e z
    have hZ : FZ z = uvOrderedCumulant P C := by
      change physicalRelativeCumulant μ ht (mix ∘ χ true) e z = _
      rw [hMixZ]
      exact uvOrderedCumulant_comp_measurePreserving
        (measurePreserving_physicalScreeningProductLaw_fst P L q) C (fun i ↦
          measurable_kernelPair hZApply (physicalHeatVector ht (a (i,false))) (physicalHeatVector ht (a (i,true))))
    have h := hNear W hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₁ hπ hTime
      (fun i ↦ a (i,false)) (fun i ↦ a (i,true))
    change ‖uvOrderedCumulant P A-uvOrderedCumulant P C‖ ≤ _ at h
    change ‖FV z-FZ z‖ ≤ _
    rw [hV,hZ]
    refine h.trans_eq ?_
    simp only [Fintype.card_fin,show (2 : ℕ)+1 = 3 by decide]
    change M*(r⁻¹^6)^2*g^3 = _
    rw [inv_pow,inv_pow,div_eq_mul_inv]
    ring
  have hFar' (z : Fin 3 → UnitTorus) :
      ‖F z‖ ≤ ((2*D)/(r^6)^2)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
    have hBound (v : Bool) : ‖physicalRelativeCumulant μ ht (mix ∘ χ v) e z‖ ≤
        (D/(r^6)^2)*Real.exp (-(γ*(uvVertexDiameter (Fin.cons 0 z)/r))) := by
      have h := hDecay φ W hB.le hε hr hr₁ hπ hTime strength counterterm L q
        ((abs_of_pos (show 0 < coupling strength ε from hg)).trans_le hg₁)
        hReach (fun _ ↦ v) z hGap
      simpa only [Fintype.card_fin] using h
    exact ((norm_sub_le (FV z) (FZ z)).trans (add_le_add (hBound false) (hBound true))).trans_eq (by ring)
  have hWeighted := hInt hr hg hg₁ hM (show 0 ≤ 2*D by positivity) F
    ((hFMeas false).sub (hFMeas true)) hNear' hFar'
  have hWeighted' : (∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖) ≤ A*(M+2*D)*(1-Real.log g)^20*g^3 := by
    norm_num [ordinaryCumulantNorm,scaledCumulantNorm] at hWeighted
    exact hWeighted
  have hWInt (v : Bool) : Integrable (fun z ↦ uvScaledExteriorWeight r 8 z *
      ‖physicalRelativeCumulant μ ht (mix ∘ χ v) e z‖) := by
    have h := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ₃ hα hr hB.le hε hr₁ hπ hTime
      φ W strength counterterm L q (fun _ : Fin 2 ↦ v) (by simp) hGap
    exact h.2.2 e
  have hI (v : Bool) : Integrable (physicalRelativeCumulant μ ht (mix ∘ χ v) e) :=
    (hWInt v).mono' (hFMeas v).aestronglyMeasurable (.of_forall fun z ↦
      le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le hr 8 z))
  have hWI : Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖F z‖) := by
    refine ((hWInt false).add (hWInt true)).mono'
      (((uvScaledExteriorWeight_continuous (n := 3) r 8 1).measurable.mul
        (((hFMeas false).sub (hFMeas true)).norm)).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    have hw := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
    rw [Real.norm_of_nonneg (mul_nonneg hw (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le (FV z) (FZ z)) hw).trans_eq (mul_add _ _ _)
  have hVMass : (∫ z, FV z) = physicalTestedCovariance μ X X := by
    change (∫ z, physicalRelativeCumulant μ ht (mix ∘ χ false) e z) = _
    rw [hMixV]
    exact integral_physicalCoarseRelativeCovariance_eq_zeroMode hm hr hδ₃ hα hB.le hε hr₁ hπ hTime
      φ W strength counterterm L q hGap
  have hZMass : (∫ z, FZ z) = (g : ℂ)^2 :=
    integral_physicalRelativePureNoiseCumulant_eq_coupling_sq hm hr hδ₃ hα hB.le hε hr₁ hπ hTime
      φ W strength counterterm L q e hGap
  rw [← hVMass,← hZMass,← integral_sub (hI false) (hI true)]
  exact (norm_integral_le_integral_norm F).trans ((integral_mono ((hI false).sub (hI true)).norm hWI
    (fun z ↦ le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le hr 8 z))).trans hWeighted')

end FixedMass
