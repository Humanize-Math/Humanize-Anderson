import FixedMass.LocalizedGaussianCoordinate

/-! The continuous microscopic law depends only on the white-noise
covariance, regardless of the underlying probability space. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω} {Q : Measure Ξ}

private theorem whiteNoise_finite_characteristic [IsProbabilityMeasure P]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {I : Type} [Fintype I] (f : I → RealTorusL2) (t : EuclideanSpace ℝ I) :
    charFun (P.map (fun ω ↦ (WithLp.equiv 2 (I → ℝ)).symm (fun i ↦ W.evaluate (f i) ω))) t =
      centeredGaussianChar (‖∑ i, t i • f i‖ ^ 2) 1 := by
  let e := (WithLp.equiv 2 (I → ℝ)).symm
  let A (ω : Ω) : EuclideanSpace ℝ I := e (fun i ↦ W.evaluate (f i) ω)
  have hA : Measurable A := (PiLp.continuous_equiv_symm 2 (fun _ : I ↦ ℝ)).measurable.comp
    (measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (f i))
  let g (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hg : Continuous g := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hPhase : Continuous (fun y : EuclideanSpace ℝ I ↦ g ⟪y,t⟫_ℝ) :=
    hg.comp (continuous_id.inner continuous_const)
  change (∫ y, g ⟪y,t⟫_ℝ ∂P.map A) = _
  rw [integral_map hA.aemeasurable hPhase.aestronglyMeasurable,
    ← W.testedCharacteristic_evaluate (∑ i, t i • f i) 1]
  apply integral_congr_ae
  filter_upwards [W.ae_evaluate_finset_smul Finset.univ (fun i ↦ t i) f] with ω hω
  change g ⟪A ω,t⟫_ℝ = g (1 * W.evaluate (∑ i, t i • f i) ω)
  rw [one_mul, ← hω]
  congr 1

private theorem whiteNoise_finite_complex_law_eq [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {I : Type} [Fintype I] (f : I → RealTorusL2) :
    P.map (fun ω i ↦ (W.evaluate (f i) ω : ℂ)) =
      Q.map (fun ω i ↦ (V.evaluate (f i) ω : ℂ)) := by
  let A (ω : Ω) : EuclideanSpace ℝ I := (WithLp.equiv 2 (I → ℝ)).symm (fun i ↦ W.evaluate (f i) ω)
  let B (ω : Ξ) : EuclideanSpace ℝ I := (WithLp.equiv 2 (I → ℝ)).symm (fun i ↦ V.evaluate (f i) ω)
  have hEq : P.map A = Q.map B := by
    apply Measure.ext_of_charFun
    funext t
    exact (whiteNoise_finite_characteristic W f t).trans (whiteNoise_finite_characteristic V f t).symm
  have hE := (PiLp.continuous_equiv_symm 2 (fun _ : I ↦ ℝ)).measurable
  have hA : Measurable A := hE.comp (measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (f i))
  have hB : Measurable B := hE.comp (measurable_pi_lambda _ fun i ↦ V.measurable_evaluate (f i))
  let D (x : EuclideanSpace ℝ I) (i : I) := ((x i : ℝ) : ℂ)
  have hD : Measurable D := measurable_pi_lambda _ fun i ↦ Complex.continuous_ofReal.measurable.comp
    ((continuous_apply i).measurable.comp (PiLp.continuous_equiv 2 (fun _ : I ↦ ℝ)).measurable)
  have h := congrArg (Measure.map D) hEq
  rw [Measure.map_map hD hA, Measure.map_map hD hB] at h
  exact h

private theorem continuousNoise_map_eq_of_finite_two_spaces [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → C(UnitTorus, ℂ)) (Y : Ξ → C(UnitTorus, ℂ)) (hX : Measurable X) (hY : Measurable Y)
    (hFinite : ∀ (I : Type) [Fintype I] (x : I → UnitTorus),
      P.map (fun ω i ↦ X ω (x i)) = Q.map (fun ω i ↦ Y ω (x i))) :
    P.map X = Q.map Y := by
  let d := TopologicalSpace.denseSeq UnitTorus
  let E (f : C(UnitTorus, ℂ)) (n : ℕ) := f (d n)
  have hE : Measurable E := measurable_pi_lambda _ fun n ↦
    (continuous_eval.comp (continuous_id.prodMk (continuous_const (y := d n)))).measurable
  have hEinj : Injective E := fun f g h ↦
    ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
      f.continuous g.continuous h)
  have hEmb := hE.measurableEmbedding hEinj
  let μ : Measure (ℕ → ℂ) := P.map (E ∘ X)
  let ν : Measure (ℕ → ℂ) := Q.map (E ∘ Y)
  have hmX := hE.comp hX
  have hmY := hE.comp hY
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hEq : μ = ν := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ ↦ ℂ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro S hS
      obtain ⟨j,T,hT,rfl⟩ := (mem_measurableCylinders _).mp hS
      have hr : Measurable (j.restrict : (ℕ → ℂ) → (j → ℂ)) :=
        measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : ℕ)
      rw [cylinder, ← Measure.map_apply hr hT, ← Measure.map_apply hr hT]
      dsimp only [μ,ν]
      rw [Measure.map_map hr hmX, Measure.map_map hr hmY]
      exact congrArg (fun m : Measure (j → ℂ) ↦ m T) (hFinite j (fun i ↦ d i))
    · dsimp [μ,ν]
      rw [Measure.map_apply hmX MeasurableSet.univ, Measure.map_apply hmY MeasurableSet.univ]
      simp
  have hEq' : (P.map X).map E = (Q.map Y).map E := by
    rw [Measure.map_map hE hX, Measure.map_map hE hY]
    exact hEq
  ext S hS
  have h := congrArg (fun m : Measure (ℕ → ℂ) ↦ m (E '' S)) hEq'
  simpa only [hEmb.map_apply, hEmb.injective.preimage_image] using h

/-- Every real white-noise witness gives the same continuous mollified
sample law at the given positive microscopic scale. -/
theorem UnitTorusMollifier.law_sample_eq_of_whiteNoiseLaw [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) : P.map (φ.sample W ε) = Q.map (φ.sample V ε) := by
  apply continuousNoise_map_eq_of_finite_two_spaces _ _ (φ.measurable_sample W ε)
    (φ.measurable_sample V ε)
  intro I _ x
  have hW : (fun ω i ↦ φ.sample W ε ω (x i)) =ᵐ[P]
      fun ω i ↦ (W.evaluate (φ.test hε (x i)) ω : ℂ) := by
    filter_upwards [ae_all_iff.2 (fun i : I ↦ φ.sample_ae W hε (x i))] with ω h
    exact funext h
  have hV : (fun ω i ↦ φ.sample V ε ω (x i)) =ᵐ[Q]
      fun ω i ↦ (V.evaluate (φ.test hε (x i)) ω : ℂ) := by
    filter_upwards [ae_all_iff.2 (fun i : I ↦ φ.sample_ae V hε (x i))] with ω h
    exact funext h
  rw [Measure.map_congr hW, Measure.map_congr hV]
  exact whiteNoise_finite_complex_law_eq W V (fun i ↦ φ.test hε (x i))

theorem whiteNoise_countable_complex_test_law_eq [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {I : Type} [Countable I] (f : I → RealTorusL2) :
    P.map (fun ω i ↦ (W.evaluate (f i) ω : ℂ)) =
      Q.map (fun ω i ↦ (V.evaluate (f i) ω : ℂ)) := by
  let F (ω : Ω) (i : I) := (W.evaluate (f i) ω : ℂ)
  let G (ω : Ξ) (i : I) := (V.evaluate (f i) ω : ℂ)
  have hF : Measurable F := measurable_pi_lambda _ fun i ↦
    Complex.continuous_ofReal.measurable.comp (W.measurable_evaluate (f i))
  have hG : Measurable G := measurable_pi_lambda _ fun i ↦
    Complex.continuous_ofReal.measurable.comp (V.measurable_evaluate (f i))
  letI : IsProbabilityMeasure (P.map F) := isProbabilityMeasure_map hF.aemeasurable
  change P.map F = Q.map G
  apply ext_of_generate_finite (measurableCylinders (fun _ : I ↦ ℂ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨j,T,hT,rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (I → ℂ) → (j → ℂ)) :=
      measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : I)
    rw [cylinder,← Measure.map_apply hr hT,← Measure.map_apply hr hT,Measure.map_map hr hF,Measure.map_map hr hG]
    exact congrArg (fun m : Measure (j → ℂ) ↦ m T) (whiteNoise_finite_complex_law_eq W V (fun i : j ↦ f i))
  · rw [Measure.map_apply hF MeasurableSet.univ,Measure.map_apply hG MeasurableSet.univ]
    simp

end FixedMass
