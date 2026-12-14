import FixedMass.PhysicalPairedGaussianContourLaw
import FixedMass.PhysicalPairedGaussianMarksLaw

/-! An additional white-noise coordinate orthogonal to the shared
Gaussian direction may be conditioned on together with the two
residual fields. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledGaussianExtraProbe_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem pairedLocalCubeMollifiedRemainder_extraProbe_coordinate_prod
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A T : Set UnitTorus) (hA : MeasurableSet A) (hT : MeasurableSet T)
    (hVol : 0 < (volume : Measure UnitTorus).real T) (ℓ : UnitTorusPairedGaussianTest)
    (hℓ : ⟪pairedLocalCubeGaussianDirection r A T hA hT,ℓ⟫_ℝ = 0) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A T hA hT
    let t := pairedLocalCubeCoordinate W V r A T hA hT
    let c := pairedLocalCubeGaussianDirection r A T hA hT
    let F (p : Ω × Ξ) := (U p,pairedWhiteNoiseEvaluate W V ℓ p)
    (P.prod Q).map (fun p ↦ (F p,t p)) =
      ((P.prod Q).map F).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) := by
  intro U t c F
  let d := TopologicalSpace.denseSeq UnitTorus
  let f (i : Bool × ℕ) := if i.1 then pairedResampledGaussianTest A hA (φ.test hε (d i.2))
    else pairedOriginalGaussianTest (φ.test hε (d i.2))
  let tests : Option (Bool × ℕ) → UnitTorusPairedGaussianTest := fun i ↦ i.elim ℓ f
  let X (p : Ω × Ξ) (i : Option (Bool × ℕ)) := pairedWhiteNoiseEvaluate W V (tests i) p - ⟪c,tests i⟫_ℝ*t p
  let G (x : Option (Bool × ℕ) → ℝ) :=
    ((microscopicSampleFromProbes (fun i ↦ (x (some (false,i)) : ℂ)),
      microscopicSampleFromProbes (fun i ↦ (x (some (true,i)) : ℂ))),x none)
  have hG : Measurable G :=
    ((measurable_microscopicSampleFromProbes.comp (measurable_pi_lambda _ fun i ↦
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (some (false,i))))).prodMk
        (measurable_microscopicSampleFromProbes.comp (measurable_pi_lambda _ fun i ↦
          Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (some (true,i)))))).prodMk
      (measurable_pi_apply none)
  have ht : Measurable t := measurable_pairedWhiteNoiseEvaluate W V _
  have hX : Measurable X := measurable_pi_lambda _ fun i ↦
    (measurable_pairedWhiteNoiseEvaluate W V (tests i)).sub (ht.const_mul _)
  have hc : c ≠ 0 := pairedLocalCubeGaussianDirection_ne_zero hr A T hA hT hVol
  have hLaw : (P.prod Q).map (fun p ↦ (X p,t p)) =
      ((P.prod Q).map X).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) :=
    pairedWhiteNoise_coordinate_remainder_prod W V tests c hc
  have hLawG := congrArg (Measure.map (Prod.map G (id : ℝ → ℝ))) hLaw
  rw [Measure.map_map (hG.prodMap measurable_id) (hX.prodMk ht),
    ← Measure.map_prod_map _ _ hG measurable_id,Measure.map_id,Measure.map_map hG hX] at hLawG
  have hFst (i : ℕ) : (fun p ↦ (U p).1 (d i)) =ᵐ[P.prod Q] fun p ↦ (X p (some (false,i)) : ℂ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (φ.sample_ae W hε (d i)),
      pairedWhiteNoiseEvaluate_originalTest_ae W V (φ.test hε (d i))] with p hp hTest
    have hInner : ⟪c,tests (some (false,i))⟫_ℝ = ⟪localCubeGaussianDirection r T hT,φ.test hε (d i)⟫_ℝ :=
      inner_pairedLocalCubeGaussianDirection_originalTest r A T hA hT (φ.test hε (d i))
    change (φ.sample W ε p.1-(t p : ℂ) • φ.coordinateProfile hε (localCubeGaussianDirection r T hT)) (d i) = _
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,hp]
    change (W.evaluate (φ.test hε (d i)) p.1 : ℂ) -
        (t p : ℂ)*(⟪localCubeGaussianDirection r T hT,φ.test hε (d i)⟫_ℝ : ℂ) = _
    simp only [X,hInner,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (t p : ℂ)]
    rw [show pairedWhiteNoiseEvaluate W V (tests (some (false,i))) p = _ from hTest]
  have hSnd (i : ℕ) : (fun p ↦ (U p).2 (d i)) =ᵐ[P.prod Q] fun p ↦ (X p (some (true,i)) : ℂ) := by
    let W' := regionalResampledWhiteNoise W V Aᶜ hA.compl
    filter_upwards [φ.sample_ae W' hε (d i)] with p hp
    have hInner : ⟪c,tests (some (true,i))⟫_ℝ = ⟪localCubeGaussianDirection r T hT,φ.test hε (d i)⟫_ℝ :=
      inner_pairedLocalCubeGaussianDirection_resampledTest r A T hA hT (φ.test hε (d i))
    change (φ.sample W' ε p-(t p : ℂ) • φ.coordinateProfile hε (localCubeGaussianDirection r T hT)) (d i) = _
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,hp]
    change (W'.evaluate (φ.test hε (d i)) p : ℂ) -
        (t p : ℂ)*(⟪localCubeGaussianDirection r T hT,φ.test hε (d i)⟫_ℝ : ℂ) = _
    simp only [X,hInner,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (t p : ℂ)]
    rw [show pairedWhiteNoiseEvaluate W V (tests (some (true,i))) p = _ from
      pairedWhiteNoiseEvaluate_resampledTest W V A hA (φ.test hε (d i)) p]
  have hFG : F =ᵐ[P.prod Q] G ∘ X := by
    filter_upwards [ae_all_iff.mpr hFst,ae_all_iff.mpr hSnd] with p hp hq
    apply Prod.ext
    · apply Prod.ext
      · change (U p).1 = microscopicSampleFromProbes (fun i ↦ (X p (some (false,i)) : ℂ))
        rw [← funext hp]
        exact (microscopicSampleFromProbes_dense (U p).1).symm
      · change (U p).2 = microscopicSampleFromProbes (fun i ↦ (X p (some (true,i)) : ℂ))
        rw [← funext hq]
        exact (microscopicSampleFromProbes_dense (U p).2).symm
    · change pairedWhiteNoiseEvaluate W V ℓ p = X p none
      change pairedWhiteNoiseEvaluate W V ℓ p = pairedWhiteNoiseEvaluate W V ℓ p-⟪c,ℓ⟫_ℝ*t p
      have hℓ' : ⟪c,ℓ⟫_ℝ = 0 := hℓ
      rw [hℓ',zero_mul,sub_zero]
  have hPair : (fun p ↦ (F p,t p)) =ᵐ[P.prod Q] Prod.map G id ∘ fun p ↦ (X p,t p) :=
    hFG.mono fun _ eq ↦ Prod.ext eq rfl
  rw [Measure.map_congr hPair,Measure.map_congr hFG]
  exact hLawG

end
end FixedMass
