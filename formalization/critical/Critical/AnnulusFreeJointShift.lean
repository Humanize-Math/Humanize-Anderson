import FixedMass.MicroscopicNoiseSymmetry
import Critical.AnnulusFreeCoincidence

/-! The characteristic function argument for a finite set of noise probes follows
FixedMass.MicroscopicNoiseSymmetry. The resulting coupling below is simultaneous
for a countable family of cutoffs on a single noise realization. -/
open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace Critical.Tangent.FreeSum
open FixedMass

local instance annularCplShiftFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem isometric_tests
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

theorem isometric_samples (φ : UnitTorusMollifier)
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

theorem shifted_coordinates
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ψ : ℕ → UnitTorusMollifier) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n) (z : UnitTorus) :
    let T := TopologicalSpace.denseSeq UnitTorus
    let X (ω : Ω) (i : ℕ × ℕ) := (ψ i.1).sample W (ε i.1) ω (T i.2)
    let Y (ω : Ω) (i : ℕ × ℕ) := (ψ i.1).sample W (ε i.1) ω (T i.2 - z)
    P.map X = P.map Y := by
  intro T X Y
  let e : C(UnitTorus,UnitTorus) := ⟨(· - z), continuous_id.sub continuous_const⟩
  have hp : MeasurePreserving e (volume : Measure UnitTorus) volume := by
    simpa only [e,ContinuousMap.coe_mk,sub_eq_add_neg, MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right (volume : Measure UnitTorus) (-z)
  let J : RealTorusL2 →ₗᵢ[ℝ] RealTorusL2 := Lp.compMeasurePreservingₗᵢ ℝ e hp
  have hm (i : ℕ × ℕ) (u : UnitTorus) :
      Measurable (fun ω => (ψ i.1).sample W (ε i.1) ω u) :=
    (continuous_eval.comp (continuous_id.prodMk (continuous_const (y := u)))).measurable.comp
      ((ψ i.1).measurable_sample W _)
  apply coordinates (X := X) (Y := Y) (measurable_pi_lambda _ fun i => hm i (T i.2))
    (measurable_pi_lambda _ fun i => hm i (T i.2 - z))
  intro s
  let f (i : s) := (ψ i.val.1).test (he i.val.1) (e (T i.val.2))
  have hl : (fun ω (i : s) => X ω i) =ᵐ[P] fun ω i => (W.evaluate (J (f i)) ω : ℂ) := by
    filter_upwards [ae_all_iff.mpr (fun i : s =>
      (ψ i.val.1).sample_ae W (he i.val.1) (T i.val.2))] with ω hω
    funext i
    have hu : J (f i) = (ψ i.val.1).test (he i.val.1) (T i.val.2) := by
      apply isometric_samples
      intro x y
      simp only [e,ContinuousMap.coe_mk,sub_sub_sub_cancel_right]
    rw [hu]
    exact hω i
  have hr : (fun ω (i : s) => Y ω i) =ᵐ[P] fun ω i => (W.evaluate (f i) ω : ℂ) := by
    filter_upwards [ae_all_iff.mpr (fun i : s =>
      (ψ i.val.1).sample_ae W (he i.val.1) (e (T i.val.2)))] with ω hω
    exact funext hω
  rw [Measure.map_congr hl,Measure.map_congr hr]
  exact isometric_tests W f J

end Critical.Tangent.FreeSum
