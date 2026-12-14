import FixedMass.RegionalGaussianResampling

/-! Inside the replacement region, the stitched continuous mollified
field equals the independent replacement sample on the needed ball. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap

namespace FixedMass
noncomputable section

local instance physicalCoupledGaussianInside_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem regionalResampledWhiteNoise_evaluate_outside
    {X Ω Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ρ : Measure X} {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q) (A : Set X) (hA : MeasurableSet A)
    (f : Lp ℝ 2 ρ) (hf : ∀ᵐ x ∂ρ, x ∈ A → f x = 0) :
    (fun p ↦ (regionalResampledWhiteNoise W V A hA).evaluate f p) =ᵐ[P.prod Q]
      fun p ↦ V.evaluate f p.2 := by
  have hPart : whiteNoiseRegionalTest Aᶜ hA.compl f = f :=
    whiteNoiseRegionalTest_eq_self_of_support Aᶜ hA.compl f
      (hf.mono fun _ hx hx' ↦ hx (by simpa using hx'))
  have hInside : whiteNoiseRegionalTest A hA f = 0 := by
    have h := whiteNoiseRegionalTest_add_compl A hA f
    rw [hPart] at h
    exact add_right_cancel (h.trans (zero_add f).symm)
  have hZero := W.linearIsometry_coeFn (0 : Lp ℝ 2 ρ)
  rw [map_zero] at hZero
  have hW : W.evaluate (0 : Lp ℝ 2 ρ) =ᵐ[P] (fun _ ↦ 0) :=
    hZero.symm.trans (Lp.coeFn_zero ℝ 2 P)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hW] with p hp
  change W.evaluate (whiteNoiseRegionalTest A hA f) p.1 +
    V.evaluate (whiteNoiseRegionalTest Aᶜ hA.compl f) p.2 = V.evaluate f p.2
  rw [hPart,hInside,hp,zero_add]

theorem UnitTorusMollifier.sample_eq_replacement_inside_resampling
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (z : UnitTorus) {R : ℝ} (hR : 0 ≤ R) (A : Set UnitTorus) (hA : MeasurableSet A)
    (hRegion : Metric.closedBall z (R+ε*φ.radius) ⊆ A) :
    ∀ᵐ p ∂P.prod Q, ∀ x ∈ Metric.closedBall z R,
      φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p x = φ.sample V ε p.2 x := by
  let E := Metric.closedBall z R
  letI : Nonempty E := ⟨⟨z,Metric.mem_closedBall_self hR⟩⟩
  let d := TopologicalSpace.denseSeq E
  let W' := regionalResampledWhiteNoise W V Aᶜ hA.compl
  have hEval (i : ℕ) :
      (fun p ↦ φ.sample W' ε p (d i).1) =ᵐ[P.prod Q] fun p ↦ φ.sample V ε p.2 (d i).1 := by
    let f := φ.test hε (d i).1
    have hSupp : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∈ Aᶜ → f y = 0 :=
      (φ.test_zero_outside_enlargedBall hε z R (d i).2).mono
        (fun _ h hh ↦ h (fun hy ↦ hh (hRegion hy)))
    filter_upwards [φ.sample_ae W' hε (d i).1,
      Measure.quasiMeasurePreserving_snd.ae (φ.sample_ae V hε (d i).1),
      regionalResampledWhiteNoise_evaluate_outside W V Aᶜ hA.compl f hSupp] with p h₁ h₂ h₃
    exact h₁.trans ((congrArg Complex.ofReal h₃).trans h₂.symm)
  filter_upwards [ae_all_iff.2 hEval] with p hp
  have hEq : (fun x : E ↦ φ.sample W' ε p x.1) = fun x : E ↦ φ.sample V ε p.2 x.1 :=
    (TopologicalSpace.denseRange_denseSeq E).equalizer
      ((φ.sample W' ε p).continuous.comp continuous_subtype_val)
      ((φ.sample V ε p.2).continuous.comp continuous_subtype_val) (funext hp)
  exact fun x hx ↦ congrFun hEq (⟨x,hx⟩ : E)

end
end FixedMass
