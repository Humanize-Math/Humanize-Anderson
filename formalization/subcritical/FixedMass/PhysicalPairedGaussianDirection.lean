import FixedMass.PairedWhiteNoiseCoordinate
import FixedMass.PhysicalInverseLocalGaussianDirection
import FixedMass.RegionalNoiseProbeReconstruction

/-! The shared Gaussian shift of the original field and its local
resampling. The two copies use identical deterministic mollified profiles. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalPairedGaussianDirection_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev UnitTorusPairedGaussianTest := PairedWhiteNoiseTest (volume : Measure UnitTorus)

def pairedLocalCubeGaussianDirection
    (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    UnitTorusPairedGaussianTest :=
  (WithLp.equiv 2 (RealTorusL2 × RealTorusL2)).symm
    (localCubeGaussianDirection r B hB,localCubeGaussianDirection r (A∩B) (hA.inter hB))

theorem norm_sq_pairedLocalCubeGaussianDirection (r : ℝ) (A B : Set UnitTorus)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ‖pairedLocalCubeGaussianDirection r A B hA hB‖^2 =
      r⁻¹^4*((volume : Measure UnitTorus).real B+(volume : Measure UnitTorus).real (A∩B)) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖localCubeGaussianDirection r B hB‖^2 + ‖localCubeGaussianDirection r (A∩B) (hA.inter hB)‖^2 = _
  rw [norm_sq_localCubeGaussianDirection,norm_sq_localCubeGaussianDirection]
  ring

theorem pairedLocalCubeGaussianDirection_ne_zero {r : ℝ} (hr : 0 < r)
    (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hVol : 0 < (volume : Measure UnitTorus).real B) :
    pairedLocalCubeGaussianDirection r A B hA hB ≠ 0 := by
  intro h
  have hNorm := norm_sq_pairedLocalCubeGaussianDirection r A B hA hB
  rw [h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hNorm
  have hPos : 0 < r⁻¹^4*((volume : Measure UnitTorus).real B+(volume : Measure UnitTorus).real (A∩B)) :=
    mul_pos (pow_pos (inv_pos.mpr hr) _) (add_pos_of_pos_of_nonneg hVol ENNReal.toReal_nonneg)
  exact hPos.ne' hNorm.symm

def pairedOriginalGaussianTest (f : RealTorusL2) : UnitTorusPairedGaussianTest :=
  (WithLp.equiv 2 (RealTorusL2 × RealTorusL2)).symm (f,0)

def pairedResampledGaussianTest (A : Set UnitTorus) (hA : MeasurableSet A)
    (f : RealTorusL2) : UnitTorusPairedGaussianTest :=
  (WithLp.equiv 2 (RealTorusL2 × RealTorusL2)).symm
    (whiteNoiseRegionalTest Aᶜ hA.compl f,whiteNoiseRegionalTest A hA f)

private theorem inner_localCube_inter_regionalTest_eq
    (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B) (f : RealTorusL2) :
    ⟪localCubeGaussianDirection r (A∩B) (hA.inter hB),whiteNoiseRegionalTest A hA f⟫_ℝ =
      ⟪localCubeGaussianDirection r B hB,whiteNoiseRegionalTest A hA f⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [localCubeGaussianDirection_coe r B hB,localCubeGaussianDirection_coe r (A∩B) (hA.inter hB),
    whiteNoiseRegionalTest_coe A hA f] with x hx hx' hTest
  rw [hx,hx',hTest]
  by_cases h : x ∈ A
  · by_cases hB' : x ∈ B <;> simp [h,hB']
  · simp [h]

theorem inner_pairedLocalCubeGaussianDirection_originalTest
    (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B) (f : RealTorusL2) :
    ⟪pairedLocalCubeGaussianDirection r A B hA hB,pairedOriginalGaussianTest f⟫_ℝ =
      ⟪localCubeGaussianDirection r B hB,f⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪localCubeGaussianDirection r B hB,f⟫_ℝ +
    ⟪localCubeGaussianDirection r (A∩B) (hA.inter hB),(0 : RealTorusL2)⟫_ℝ = _
  rw [inner_zero_right,add_zero]

theorem inner_pairedLocalCubeGaussianDirection_resampledTest
    (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B) (f : RealTorusL2) :
    ⟪pairedLocalCubeGaussianDirection r A B hA hB,pairedResampledGaussianTest A hA f⟫_ℝ =
      ⟪localCubeGaussianDirection r B hB,f⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  change ⟪localCubeGaussianDirection r B hB,whiteNoiseRegionalTest Aᶜ hA.compl f⟫_ℝ +
    ⟪localCubeGaussianDirection r (A∩B) (hA.inter hB),whiteNoiseRegionalTest A hA f⟫_ℝ = _
  rw [inner_localCube_inter_regionalTest_eq,← inner_add_right,add_comm
    (whiteNoiseRegionalTest Aᶜ hA.compl f),whiteNoiseRegionalTest_add_compl]

theorem pairedWhiteNoiseEvaluate_originalTest_ae
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    (f : RealTorusL2) :
    pairedWhiteNoiseEvaluate W V (pairedOriginalGaussianTest f) =ᵐ[P.prod Q]
      fun p ↦ W.evaluate f p.1 := by
  have hZero := V.linearIsometry_coeFn (0 : RealTorusL2)
  rw [map_zero] at hZero
  have hV : V.evaluate (0 : RealTorusL2) =ᵐ[Q] (fun _ ↦ 0) :=
    hZero.symm.trans (Lp.coeFn_zero ℝ 2 Q)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hV] with p hp
  change W.evaluate f p.1 + V.evaluate (0 : RealTorusL2) p.2 = W.evaluate f p.1
  rw [hp,add_zero]

theorem pairedWhiteNoiseEvaluate_resampledTest
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    (A : Set UnitTorus) (hA : MeasurableSet A) (f : RealTorusL2) (p : Ω × Ξ) :
    pairedWhiteNoiseEvaluate W V (pairedResampledGaussianTest A hA f) p =
      (regionalResampledWhiteNoise W V Aᶜ hA.compl).evaluate f p := by
  change W.evaluate (whiteNoiseRegionalTest Aᶜ hA.compl f) p.1 +
    V.evaluate (whiteNoiseRegionalTest A hA f) p.2 =
      W.evaluate (whiteNoiseRegionalTest Aᶜ hA.compl f) p.1 +
        V.evaluate (whiteNoiseRegionalTest Aᶜᶜ hA.compl.compl f) p.2
  congr 2
  apply Lp.ext
  filter_upwards [whiteNoiseRegionalTest_coe A hA f,whiteNoiseRegionalTest_coe Aᶜᶜ hA.compl.compl f]
    with x h₁ h₂
  rw [h₁,h₂,compl_compl]

end FixedMass
