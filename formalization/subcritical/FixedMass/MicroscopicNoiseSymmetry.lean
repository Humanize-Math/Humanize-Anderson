import FixedMass.LocalizedGaussianCoordinate
import FixedMass.PoissonCandidateSymmetry

/-! Stationarity and simultaneous reflection of the actual
continuous mollified white-noise law. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem whiteNoise_map_finite_isometry
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {I : Type*} [Fintype I] (f : I → RealTorusL2) (J : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2) :
    P.map (fun ω i ↦ (W.evaluate (J (f i)) ω : ℂ)) =
      P.map (fun ω i ↦ (W.evaluate (f i) ω : ℂ)) := by
  let e := (WithLp.equiv 2 (I → ℝ)).symm
  have hE := (PiLp.continuous_equiv_symm 2 (fun _ : I ↦ ℝ)).measurable
  have hCast : Measurable (fun x : EuclideanSpace ℝ I ↦ fun i ↦ ((x i : ℝ) : ℂ)) :=
    measurable_pi_lambda _ fun i ↦ Complex.continuous_ofReal.measurable.comp
      ((continuous_apply i).measurable.comp (PiLp.continuous_equiv 2 (fun _ : I ↦ ℝ)).measurable)
  let A (g : I → RealTorusL2) (ω : Ω) : EuclideanSpace ℝ I := e (fun i ↦ W.evaluate (g i) ω)
  have hA (g : I → RealTorusL2) : Measurable (A g) :=
    hE.comp (measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (g i))
  have hChar (g : I → RealTorusL2) (t : EuclideanSpace ℝ I) :
      charFun (P.map (A g)) t = centeredGaussianChar (‖∑ i, t i • g i‖ ^ 2) 1 := by
    let p (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
    have hp : Continuous p :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hPhase : Continuous (fun y : EuclideanSpace ℝ I ↦ p ⟪y,t⟫_ℝ) :=
      hp.comp (continuous_id.inner continuous_const)
    change (∫ y, p ⟪y,t⟫_ℝ ∂P.map (A g)) = _
    rw [integral_map (hA g).aemeasurable hPhase.aestronglyMeasurable,
      ← W.testedCharacteristic_evaluate (∑ i, t i • g i) 1]
    apply integral_congr_ae
    filter_upwards [W.ae_evaluate_finset_smul Finset.univ (fun i ↦ t i) g] with ω hω
    change p ⟪A g ω,t⟫_ℝ = p (1 * W.evaluate (∑ i, t i • g i) ω)
    rw [one_mul, ← hω]
    congr 1
  have hEq : P.map (A (J ∘ f)) = P.map (A f) := by
    apply Measure.ext_of_charFun
    funext t
    rw [hChar, hChar]
    have hSum : (∑ i, t i • (J ∘ f) i) = J (∑ i, t i • f i) := by
      simp [Function.comp_def, map_sum]
    rw [hSum, J.norm_map]
  have h := congrArg (Measure.map (fun x : EuclideanSpace ℝ I ↦ fun i ↦ ((x i : ℝ) : ℂ))) hEq
  rw [Measure.map_map hCast (hA _), Measure.map_map hCast (hA _)] at h
  exact h

private theorem continuousNoise_map_eq_of_finite
    (X Y : Ω → C(UnitTorus, ℂ)) (hX : Measurable X) (hY : Measurable Y)
    (hFinite : ∀ (I : Type) [Fintype I] (x : I → UnitTorus),
      P.map (fun ω i ↦ X ω (x i)) = P.map (fun ω i ↦ Y ω (x i))) :
    P.map X = P.map Y := by
  let d := TopologicalSpace.denseSeq UnitTorus
  let E (f : C(UnitTorus, ℂ)) (n : ℕ) := f (d n)
  have hE : Measurable E := measurable_pi_lambda _ fun n ↦
    (continuous_eval.comp (continuous_id.prodMk (continuous_const (y := d n)))).measurable
  have hEinj : Injective E := fun f g h ↦
    ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq UnitTorus).equalizer
      f.continuous g.continuous h)
  have hEmb := hE.measurableEmbedding hEinj
  let μ : Measure (ℕ → ℂ) := P.map (E ∘ X)
  let ν : Measure (ℕ → ℂ) := P.map (E ∘ Y)
  have hmX := hE.comp hX
  have hmY := hE.comp hY
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hEq : μ = ν := by
    apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ ↦ ℂ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    · intro S hS
      obtain ⟨j, T, hT, rfl⟩ := (mem_measurableCylinders _).mp hS
      have hr : Measurable (j.restrict : (ℕ → ℂ) → (j → ℂ)) :=
        measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : ℕ)
      rw [cylinder, ← Measure.map_apply hr hT, ← Measure.map_apply hr hT]
      dsimp only [μ, ν]
      rw [Measure.map_map hr hmX, Measure.map_map hr hmY]
      exact congrArg (fun m : Measure (j → ℂ) ↦ m T) (hFinite j (fun i ↦ d i))
    · dsimp [μ, ν]
      rw [Measure.map_apply hmX MeasurableSet.univ, Measure.map_apply hmY MeasurableSet.univ]
      simp
  have hEq' : (P.map X).map E = (P.map Y).map E := by
    rw [Measure.map_map hE hX, Measure.map_map hE hY]
    exact hEq
  ext S hS
  have h := congrArg (fun m : Measure (ℕ → ℂ) ↦ m (E '' S)) hEq'
  simpa only [hEmb.map_apply, hEmb.injective.preimage_image] using h

private theorem test_comp_spatial_of_invariance (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (e : C(UnitTorus, UnitTorus))
    (he : MeasurePreserving e (volume : Measure UnitTorus) volume)
    (hκ : ∀ x y, torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (e x - e y) =
      torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (x - y)) (x : UnitTorus) :
    Lp.compMeasurePreservingₗᵢ ℝ e he (φ.test hε (e x)) = φ.test hε x := by
  apply Lp.ext
  have hTest (z : UnitTorus) := microscopicNoiseTest_coe hε φ.radius_nonneg
    φ.smooth.continuous.measurable φ.support φ.bounded z
  filter_upwards [Lp.coeFn_compMeasurePreserving (φ.test hε (e x)) he,
    he.quasiMeasurePreserving.ae (hTest (e x)), hTest x] with y h₁ h₂ h₃
  have h₂' : φ.test hε (e x) (e y) =
      torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (e x - e y) := h₂
  have h₃' : φ.test hε x y = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (x - y) := h₃
  change Lp.compMeasurePreserving e he (φ.test hε (e x)) y = _
  rw [h₁, Function.comp_apply, h₂', h₃', hκ]

/-- Every Haar symmetry that preserves the actual mollifier
differences preserves the full continuous sample law. -/
theorem UnitTorusMollifier.measurePreserving_sample_precomp
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (e : C(UnitTorus, UnitTorus))
    (he : MeasurePreserving e (volume : Measure UnitTorus) volume)
    (hκ : ∀ x y, torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (e x - e y) =
      torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (x - y)) :
    MeasurePreserving (fun u : C(UnitTorus, ℂ) ↦ u.comp e)
      (P.map (φ.sample W ε)) (P.map (φ.sample W ε)) := by
  have hC : Measurable (fun u : C(UnitTorus, ℂ) ↦ u.comp e) :=
    (ContinuousMap.continuous_precomp e).measurable
  refine ⟨hC, ?_⟩
  rw [Measure.map_map hC (φ.measurable_sample W ε)]
  apply continuousNoise_map_eq_of_finite _ _ (hC.comp (φ.measurable_sample W ε))
    (φ.measurable_sample W ε)
  intro I _ x
  let J : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2 := Lp.compMeasurePreservingₗᵢ ℝ e he
  let f (i : I) := φ.test hε (e (x i))
  have hLeft : (fun ω i ↦ ((φ.sample W ε ω).comp e) (x i)) =ᵐ[P]
      fun ω i ↦ (W.evaluate (f i) ω : ℂ) := by
    filter_upwards [ae_all_iff.2 (fun i : I ↦ φ.sample_ae W hε (e (x i)))] with ω hω
    exact funext hω
  have hRight : (fun ω i ↦ φ.sample W ε ω (x i)) =ᵐ[P]
      fun ω i ↦ (W.evaluate (J (f i)) ω : ℂ) := by
    filter_upwards [ae_all_iff.2 (fun i : I ↦ φ.sample_ae W hε (x i))] with ω hω
    funext i
    rw [show J (f i) = φ.test hε (x i) from test_comp_spatial_of_invariance φ hε e he hκ (x i)]
    exact hω i
  change P.map (fun ω i ↦ ((φ.sample W ε ω).comp e) (x i)) =
    P.map (fun ω i ↦ φ.sample W ε ω (x i))
  rw [Measure.map_congr hLeft, Measure.map_congr hRight]
  exact (whiteNoise_map_finite_isometry W f J).symm

theorem UnitTorusMollifier.measurePreserving_sample_translate
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) (a : UnitTorus) :
    MeasurePreserving
      (fun u : C(UnitTorus, ℂ) ↦ u.comp ⟨(· - a), continuous_id.sub continuous_const⟩)
      (P.map (φ.sample W ε)) (P.map (φ.sample W ε)) := by
  apply φ.measurePreserving_sample_precomp W hε
  · simpa only [sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right (volume : Measure UnitTorus) (-a)
  · intro x y
    change torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) ((x - a) - (y - a)) = _
    rw [show (x - a) - (y - a) = x - y by abel]

private theorem microscopicTorusMollifier_even (φ : UnitTorusMollifier) (ε : ℝ) (x : UnitTorus) :
    torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-x) =
      torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x := by
  let ψ := realMollifierDilation4 ε φ.φ
  have hψ (z : Coordinates 4) : ψ (-z) = ψ z := by
    change (ε ^ 4)⁻¹ * φ.φ (ε⁻¹ • -z) = (ε ^ 4)⁻¹ * φ.φ (ε⁻¹ • z)
    rw [smul_neg, φ.even]
  let u := torusRepresentative4 1 x
  rw [← torusProjection4_representative 1 x]
  unfold torusRealMollifier
  rw [← show torusProjection4 1 (-u) = -torusProjection4 1 u from rfl,
    torusPeriodizedMollifier_projection, torusPeriodizedMollifier_projection]
  congr 1
  unfold mollifierPeriodize
  rw [← (Equiv.neg (Grid 4)).tsum_eq
    (f := fun k : Grid 4 ↦ (ψ (-u + gridPoint 1 k) : ℂ))]
  apply tsum_congr
  intro k
  have hg : gridPoint 1 (-k) = -(gridPoint 1 k) := by funext j; simp [gridPoint]
  change (ψ (-u + gridPoint 1 (-k)) : ℂ) = (ψ (u + gridPoint 1 k) : ℂ)
  rw [hg, ← neg_add, hψ]

/-- The given even mollifier yields invariance under simultaneous
reflection of all spatial coordinates. -/
theorem UnitTorusMollifier.measurePreserving_sample_reflect
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {ε : ℝ} (hε : 0 < ε) :
    MeasurePreserving (fun u : C(UnitTorus, ℂ) ↦ u.comp ⟨Neg.neg, continuous_neg⟩)
      (P.map (φ.sample W ε)) (P.map (φ.sample W ε)) := by
  apply φ.measurePreserving_sample_precomp W hε
  · simpa [unitTorusCoordinateReflection] using
      measurePreserving_unitTorusCoordinateReflection (fun _ ↦ true)
  · intro x y
    change torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) (-x - -y) = _
    rw [show -x - -y = -(x - y) by abel]
    exact microscopicTorusMollifier_even φ ε (x - y)

end FixedMass
