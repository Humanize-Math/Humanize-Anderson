import FixedMass.PhysicalPairedGaussianDirection

/-! Joint Gaussian coordinate disintegration for the original mollified
white noise and its local independent replacement. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalPairedGaussianContourLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def pairedLocalCubeCoordinate (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B) : Ω × Ξ → ℝ :=
  pairedWhiteNoiseEvaluate W V (pairedWhiteNoiseDualDirection (pairedLocalCubeGaussianDirection r A B hA hB))

def pairedLocalCubeMollifiedRemainder (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p : Ω × Ξ) : C(UnitTorus, ℂ) × C(UnitTorus, ℂ) :=
  let t := pairedLocalCubeCoordinate W V r A B hA hB p
  let d := φ.coordinateProfile hε (localCubeGaussianDirection r B hB)
  (φ.sample W ε p.1-(t : ℂ) • d,φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p-(t : ℂ) • d)

theorem measurable_pairedLocalCubeMollifiedRemainder (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB) := by
  let t := pairedLocalCubeCoordinate W V r A B hA hB
  let d := φ.coordinateProfile hε (localCubeGaussianDirection r B hB)
  have ht : Measurable t := measurable_pairedWhiteNoiseEvaluate W V _
  have hm : Measurable (fun p ↦ (t p : ℂ) • d) :=
    (Complex.continuous_ofReal.measurable.comp ht).smul measurable_const
  exact (((φ.measurable_sample W ε).comp measurable_fst).sub hm).prodMk
    ((φ.measurable_sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε).sub hm)

/-- Both real fields are recovered with the same deterministic shift. -/
theorem pairedLocalCubeMollifiedRemainder_add (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (p : Ω × Ξ) :
    let t := (pairedLocalCubeCoordinate W V r A B hA hB p : ℂ)
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r B hB)
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB p
    (U.1+t • d,U.2+t • d) =
      (φ.sample W ε p.1,φ.sample (regionalResampledWhiteNoise W V Aᶜ hA.compl) ε p) := by
  simp only [pairedLocalCubeMollifiedRemainder,sub_add_cancel]

set_option maxHeartbeats 850000 in
theorem pairedLocalCubeMollifiedRemainder_coordinate_prod (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hVol : 0 < (volume : Measure UnitTorus).real B) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB
    let t := pairedLocalCubeCoordinate W V r A B hA hB
    let c := pairedLocalCubeGaussianDirection r A B hA hB
    (P.prod Q).map (fun p ↦ (U p,t p)) =
      ((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) := by
  intro U t c
  let d := TopologicalSpace.denseSeq UnitTorus
  let f (i : Bool × ℕ) := if i.1 then pairedResampledGaussianTest A hA (φ.test hε (d i.2))
    else pairedOriginalGaussianTest (φ.test hε (d i.2))
  let X (p : Ω × Ξ) (i : Bool × ℕ) := pairedWhiteNoiseEvaluate W V (f i) p - ⟪c,f i⟫_ℝ*t p
  let G (x : Bool × ℕ → ℝ) : C(UnitTorus, ℂ) × C(UnitTorus, ℂ) :=
    (microscopicSampleFromProbes (fun i ↦ (x (false,i) : ℂ)),
      microscopicSampleFromProbes (fun i ↦ (x (true,i) : ℂ)))
  have hG : Measurable G :=
    (measurable_microscopicSampleFromProbes.comp (measurable_pi_lambda _ fun i ↦
      Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (false,i)))).prodMk
        (measurable_microscopicSampleFromProbes.comp (measurable_pi_lambda _ fun i ↦
          Complex.continuous_ofReal.measurable.comp (measurable_pi_apply (true,i))))
  have ht : Measurable t := measurable_pairedWhiteNoiseEvaluate W V _
  have hX : Measurable X := measurable_pi_lambda _ fun i ↦
    (measurable_pairedWhiteNoiseEvaluate W V (f i)).sub (ht.const_mul _)
  have hc : c ≠ 0 := pairedLocalCubeGaussianDirection_ne_zero hr A B hA hB hVol
  have hLaw := pairedWhiteNoise_coordinate_remainder_prod W V f c hc
  change (P.prod Q).map (fun p ↦ (X p,t p)) =
    ((P.prod Q).map X).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) at hLaw
  have hLawG := congrArg (Measure.map (Prod.map G (id : ℝ → ℝ))) hLaw
  rw [Measure.map_map (hG.prodMap measurable_id) (hX.prodMk ht),
    ← Measure.map_prod_map _ _ hG measurable_id,Measure.map_id,Measure.map_map hG hX] at hLawG
  have hFst (i : ℕ) : (fun p ↦ (U p).1 (d i)) =ᵐ[P.prod Q] fun p ↦ (X p (false,i) : ℂ) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (φ.sample_ae W hε (d i)),
      pairedWhiteNoiseEvaluate_originalTest_ae W V (φ.test hε (d i))] with p hp hTest
    have hInner : ⟪c,f (false,i)⟫_ℝ = ⟪localCubeGaussianDirection r B hB,φ.test hε (d i)⟫_ℝ :=
      inner_pairedLocalCubeGaussianDirection_originalTest r A B hA hB (φ.test hε (d i))
    change (φ.sample W ε p.1-(t p : ℂ) • φ.coordinateProfile hε (localCubeGaussianDirection r B hB)) (d i) = _
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,hp]
    change (W.evaluate (φ.test hε (d i)) p.1 : ℂ) -
        (t p : ℂ)*(⟪localCubeGaussianDirection r B hB,φ.test hε (d i)⟫_ℝ : ℂ) = _
    simp only [X,hInner,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (t p : ℂ)]
    rw [show pairedWhiteNoiseEvaluate W V (f (false,i)) p = _ from hTest]
  have hSnd (i : ℕ) : (fun p ↦ (U p).2 (d i)) =ᵐ[P.prod Q] fun p ↦ (X p (true,i) : ℂ) := by
    let W' := regionalResampledWhiteNoise W V Aᶜ hA.compl
    filter_upwards [φ.sample_ae W' hε (d i)] with p hp
    have hInner : ⟪c,f (true,i)⟫_ℝ = ⟪localCubeGaussianDirection r B hB,φ.test hε (d i)⟫_ℝ :=
      inner_pairedLocalCubeGaussianDirection_resampledTest r A B hA hB (φ.test hε (d i))
    change (φ.sample W' ε p-(t p : ℂ) • φ.coordinateProfile hε (localCubeGaussianDirection r B hB)) (d i) = _
    rw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,hp]
    change (W'.evaluate (φ.test hε (d i)) p : ℂ) -
        (t p : ℂ)*(⟪localCubeGaussianDirection r B hB,φ.test hε (d i)⟫_ℝ : ℂ) = _
    simp only [X,hInner,Complex.ofReal_sub,Complex.ofReal_mul,mul_comm (t p : ℂ)]
    rw [show pairedWhiteNoiseEvaluate W V (f (true,i)) p = _ from
      pairedWhiteNoiseEvaluate_resampledTest W V A hA (φ.test hε (d i)) p]
  have hUG : U =ᵐ[P.prod Q] G ∘ X := by
    filter_upwards [ae_all_iff.mpr hFst,ae_all_iff.mpr hSnd] with p hp hq
    apply Prod.ext
    · change (U p).1 = microscopicSampleFromProbes (fun i ↦ (X p (false,i) : ℂ))
      rw [← funext hp]
      exact (microscopicSampleFromProbes_dense (U p).1).symm
    · change (U p).2 = microscopicSampleFromProbes (fun i ↦ (X p (true,i) : ℂ))
      rw [← funext hq]
      exact (microscopicSampleFromProbes_dense (U p).2).symm
  have hPair : (fun p ↦ (U p,t p)) =ᵐ[P.prod Q] Prod.map G id ∘ fun p ↦ (X p,t p) :=
    hUG.mono fun _ eq ↦ Prod.ext eq rfl
  rw [Measure.map_congr hPair,Measure.map_congr hUG]
  exact hLawG

theorem ae_pairedLocalCubeMollifiedRemainder_eq_exterior
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (z : UnitTorus) (R : ℝ) (hAin : A ⊆ Metric.closedBall z R) :
    ∀ᵐ p ∂P.prod Q, ∀ x : UnitTorus, R+ε*φ.radius < dist x z →
      (pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB p).1 x =
        (pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB p).2 x := by
  let E : Set UnitTorus := {x | R+ε*φ.radius < dist x z}
  let W' := regionalResampledWhiteNoise W V Aᶜ hA.compl
  by_cases hE : Nonempty E
  · letI := hE
    let d := TopologicalSpace.denseSeq E
    have hPoint (x : E) :
        (fun p : Ω × Ξ ↦ φ.sample W' ε p x.1) =ᵐ[P.prod Q]
          fun p ↦ φ.sample W ε p.1 x.1 := by
      have hReg : Metric.closedBall x.1 (0+ε*φ.radius) ⊆ Aᶜ := by
        intro y hy
        exact fun hMem ↦ by
          have hTriangle := dist_triangle x.1 y z
          rw [dist_comm x.1 y] at hTriangle
          exact (not_le_of_gt x.2)
            (hTriangle.trans (by linarith only [Metric.mem_closedBall.mp hy,Metric.mem_closedBall.mp (hAin hMem)]))
      filter_upwards [φ.sample_eq_after_outsideResampling W V hε x.1 (le_refl (0 : ℝ))
        Aᶜ hA.compl hReg] with p hp
      exact hp x.1 (Metric.mem_closedBall_self le_rfl)
    have hPoints : ∀ᵐ p ∂P.prod Q, ∀ i : ℕ,
        φ.sample W' ε p (d i).1 = φ.sample W ε p.1 (d i).1 :=
      ae_all_iff.mpr fun i ↦ hPoint (d i)
    filter_upwards [hPoints] with p hp
    intro x hx
    let f (z : E) := φ.sample W' ε p z.1
    let g (z : E) := φ.sample W ε p.1 z.1
    have hfg : f = g := (TopologicalSpace.denseRange_denseSeq E).equalizer
      ((φ.sample W' ε p).continuous.comp continuous_subtype_val)
      ((φ.sample W ε p.1).continuous.comp continuous_subtype_val) (funext hp)
    have h := congrFun hfg (⟨x,hx⟩ : E)
    change φ.sample W' ε p x = φ.sample W ε p.1 x at h
    simp only [pairedLocalCubeMollifiedRemainder,ContinuousMap.sub_apply]
    rw [← h]
  · apply ae_of_all
    intro p x hx
    exact (hE ⟨⟨x,hx⟩⟩).elim

end FixedMass
