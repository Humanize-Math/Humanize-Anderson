import FixedMass.PhysicalInverseSpectrum
import PAM4D.NumericalGaussianCharacteristic
import PAM4D.NoiseSampleMoments
import PAM4D.PhysicalMollifierMass
import PAM4D.ConstantNoiseMode
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Distributions.Gaussian

/-! Independence of the constant white-noise coordinate from the actual
continuous nonconstant mollified field. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContinuousMap InnerProductSpace NNReal Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
variable {P : Measure Ω} {ρ : Measure T}

theorem whiteNoise_ae_evaluate_add (W : WhiteNoiseLaw ρ P) (f g : Lp ℝ 2 ρ) :
    (fun ω => W.evaluate f ω + W.evaluate g ω) =ᵐ[P] W.evaluate (f + g) := by
  have h := W.ae_evaluate_sub (f + g) g
  rw [add_sub_cancel_right] at h
  exact h.mono fun ω hω => (eq_add_of_sub_eq hω).symm

theorem whiteNoise_ae_evaluate_real_smul (W : WhiteNoiseLaw ρ P) (a : ℝ) (f : Lp ℝ 2 ρ) :
    (fun ω => a * W.evaluate f ω) =ᵐ[P] W.evaluate (a • f) := by
  have h := W.linearIsometry_coeFn (a • f)
  rw [map_smul] at h
  filter_upwards [h, Lp.coeFn_smul a (W.linearIsometry f), W.linearIsometry_coeFn f] with ω hs hsmul hf
  simpa only [hsmul, Pi.smul_apply, hf, smul_eq_mul] using hs

theorem uvNormalMeasure_eq_gaussian :
    uvNormalMeasure = gaussianReal 0 1 := by
  rw [uvNormalMeasure, gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
  congr 1
  funext x
  simp only [Function.comp_apply, gaussianPDF, gaussianPDFReal, standardGaussianDensity,
    NNReal.coe_one, mul_one, sub_zero]
  congr 3
  ring

variable [IsProbabilityMeasure P]

theorem whiteNoise_eval_unitLaw (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) (hf : ‖f‖ = 1) :
    P.map (W.evaluate f) = uvNormalMeasure := by
  rw [uvNormalMeasure_eq_gaussian]
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun (W.measurable_evaluate f), W.testedCharacteristic_evaluate,
    hf, one_pow, charFun_gaussianReal, centeredGaussianChar]
  congr 1
  push_cast
  simp [neg_div]

/-- A Gaussian linear evaluation on a real Hilbert space separates a
test from any finite family of orthogonal tests. -/
theorem gaussian_orthogonal_finite_prod_of_linearCharacteristic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (eval : E → Ω → ℝ) (hMeas : ∀ F, Measurable (eval F))
    (hChar' : ∀ F, testedCharacteristic P (eval F) 1 = centeredGaussianChar (‖F‖^2) 1)
    (hAdd : ∀ F C, (fun ω ↦ eval F ω + eval C ω) =ᵐ[P] eval (F+C))
    (hSmul : ∀ (t : ℝ) C, (fun ω ↦ t * eval C ω) =ᵐ[P] eval (t • C))
    {I : Type*} [Fintype I] (f : I → E) (c : E)
    (hFinite : ∀ t : I → ℝ, (fun ω ↦ ∑ i, t i * eval (f i) ω) =ᵐ[P]
      eval (∑ i, t i • f i))
    (hc : ∀ i, ⟪f i, c⟫_ℝ = 0) :
    P.map (fun ω => ((fun i => eval (f i) ω), eval c ω)) =
      (P.map (fun ω i => eval (f i) ω)).prod (P.map (eval c)) := by
  classical
  let a (ω : Ω) (i : I) := eval (f i) ω
  let b := eval c
  let pack (x : (I → ℝ) × ℝ) : EuclideanSpace ℝ (I ⊕ Unit) :=
    (WithLp.equiv 2 ((I ⊕ Unit) → ℝ)).symm (Sum.elim x.1 fun _ => x.2)
  let unpack (x : EuclideanSpace ℝ (I ⊕ Unit)) : (I → ℝ) × ℝ :=
    (fun i => x (Sum.inl i), x (Sum.inr ()))
  have hP (x : (I → ℝ) × ℝ) : unpack (pack x) = x := rfl
  have ha : Measurable a := measurable_pi_lambda _ fun i => hMeas (f i)
  have hb : Measurable b := hMeas c
  have hp : Measurable pack := by
    apply (PiLp.continuous_equiv_symm 2 (fun _ : I ⊕ Unit => ℝ)).measurable.comp
    refine measurable_pi_lambda _ ?_
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact measurable_snd
  have hUn : Measurable unpack := by
    have h := (PiLp.continuous_equiv 2 (fun _ : I ⊕ Unit => ℝ)).measurable
    exact (measurable_pi_lambda _ fun i => (measurable_pi_apply (Sum.inl i)).comp h).prodMk
      ((measurable_pi_apply (Sum.inr ())).comp h)
  have hChar (t : EuclideanSpace ℝ (I ⊕ Unit)) (p : (I → ℝ) × ℝ) :
      ⟪pack p, t⟫_ℝ = (∑ i, t (Sum.inl i) * p.1 i) + t (Sum.inr ()) * p.2 := by
    simp [pack, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  let μ := P.map (fun ω => (a ω, b ω))
  let ν := (P.map a).prod (P.map b)
  have hmeas : Measurable (fun ω => (a ω, b ω)) := ha.prodMk hb
  have hμ : μ.map pack = ν.map pack := by
    apply Measure.ext_of_charFun
    funext t
    let F : E := ∑ i, t (Sum.inl i) • f i
    let C : E := t (Sum.inr ()) • c
    let p (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
    have hp' : Continuous p := by
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hPhase : Continuous (fun x : EuclideanSpace ℝ (I ⊕ Unit) => p ⟪x,t⟫_ℝ) :=
      hp'.comp (continuous_id.inner continuous_const)
    change (∫ y, p ⟪y,t⟫_ℝ ∂μ.map pack) = ∫ y, p ⟪y,t⟫_ℝ ∂ν.map pack
    rw [integral_map hp.aemeasurable hPhase.aestronglyMeasurable,
      integral_map (μ := ν) hp.aemeasurable hPhase.aestronglyMeasurable]
    have hLeft : (∫ y, p ⟪pack y,t⟫_ℝ ∂μ) =
        centeredGaussianChar (‖F + C‖ ^ 2) 1 := by
      have hMeasLoc : Measurable (fun y : (I → ℝ) × ℝ => p ⟪pack y,t⟫_ℝ) :=
        hPhase.measurable.comp hp
      dsimp only [μ]
      rw [← hChar' (F + C),
        integral_map hmeas.aemeasurable hMeasLoc.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hFinite (fun i => t (Sum.inl i)),
        hSmul (t (Sum.inr ())) c,hAdd F C] with ω hF hC hSum
      change p ⟪pack (a ω,b ω),t⟫_ℝ = _
      rw [hChar]
      change p ((∑ i, t (Sum.inl i) * a ω i) + t (Sum.inr ()) * b ω) = _
      rw [show (∑ i, t (Sum.inl i) * a ω i) = eval F ω from hF,
        show t (Sum.inr ()) * b ω = eval C ω from hC]
      change p (eval F ω + eval C ω) = p (1 * eval (F + C) ω)
      rw [one_mul, hSum]
    have hRight : (∫ y, p ⟪pack y,t⟫_ℝ ∂ν) =
        centeredGaussianChar (‖F‖ ^ 2) 1 * centeredGaussianChar (‖C‖ ^ 2) 1 := by
      have hFchar : (∫ y, p (∑ i, t (Sum.inl i) * y i) ∂P.map a) =
          centeredGaussianChar (‖F‖ ^ 2) 1 := by
        have hCont : Continuous (fun y : I → ℝ => p (∑ i, t (Sum.inl i) * y i)) :=
          hp'.comp (continuous_finset_sum _ (fun i _ =>
            continuous_const.mul (continuous_apply i)))
        rw [← hChar' F, integral_map ha.aemeasurable
          hCont.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [hFinite (fun i => t (Sum.inl i))] with ω hF
        change p (∑ i, t (Sum.inl i) * a ω i) = p (1 * eval F ω)
        rw [one_mul]
        exact congrArg p hF
      have hCchar : (∫ y, p (t (Sum.inr ()) * y) ∂P.map b) =
          centeredGaussianChar (‖C‖ ^ 2) 1 := by
        have hCont : Continuous (fun y : ℝ => p (t (Sum.inr ()) * y)) :=
          hp'.comp (continuous_const.mul continuous_id)
        rw [← hChar' C, integral_map hb.aemeasurable
          hCont.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [hSmul (t (Sum.inr ())) c] with ω hC
        change p (t (Sum.inr ()) * b ω) = p (1 * eval C ω)
        rw [one_mul]
        exact congrArg p hC
      rw [← hFchar, ← hCchar, ← integral_prod_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change p ⟪pack y,t⟫_ℝ = _
        rw [hChar]
        simp only [p, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hFC : ⟪F,C⟫_ℝ = 0 := by
      simp [F, C, sum_inner, real_inner_smul_left, real_inner_smul_right, hc]
    rw [hLeft, hRight, norm_add_sq_real, hFC]
    unfold centeredGaussianChar
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := congrArg (Measure.map unpack) hμ
  rw [Measure.map_map hUn hp, Measure.map_map hUn hp,
    show unpack ∘ pack = id from funext hP, Measure.map_id, Measure.map_id] at h
  exact h

/-- Orthogonality to one test vector yields independence for every finite
collection of white-noise observations. -/
theorem whiteNoise_orthogonal_finite_prod (W : WhiteNoiseLaw ρ P)
    {I : Type*} [Fintype I] (f : I → Lp ℝ 2 ρ) (c : Lp ℝ 2 ρ)
    (hc : ∀ i, ⟪f i, c⟫_ℝ = 0) :
    P.map (fun ω => ((fun i => W.evaluate (f i) ω), W.evaluate c ω)) =
      (P.map (fun ω i => W.evaluate (f i) ω)).prod (P.map (W.evaluate c)) :=
  gaussian_orthogonal_finite_prod_of_linearCharacteristic W.evaluate W.measurable_evaluate
    (fun F ↦ W.testedCharacteristic_evaluate F 1) (whiteNoise_ae_evaluate_add W)
    (whiteNoise_ae_evaluate_real_smul W) f c
    (fun t ↦ W.ae_evaluate_finset_smul Finset.univ t f) hc

private theorem continuousNoise_eval {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] (x : S) :
    Continuous (fun U : C(S, ℂ) => U x) :=
  continuous_eval.comp (continuous_id.prodMk (continuous_const (y := x)))

theorem continuousNoise_map_prod_of_finite
    {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [Nonempty S] [SecondCountableTopology S]
    [MeasurableSpace C(S, ℂ)] [BorelSpace C(S, ℂ)] [StandardBorelSpace C(S, ℂ)]
    (rest : Ω → C(S, ℂ)) (constant : Ω → ℝ)
    (hrest : Measurable rest) (hconstant : Measurable constant)
    (hFinite : ∀ (I : Type) [Fintype I] (x : I → S),
      P.map (fun ω => ((fun i => rest ω (x i)), constant ω)) =
        (P.map (fun ω i => rest ω (x i))).prod (P.map constant)) :
    P.map (fun ω => (rest ω, constant ω)) = (P.map rest).prod (P.map constant) := by
  let d := TopologicalSpace.denseSeq S
  let E (f : C(S, ℂ)) (n : ℕ) := f (d n)
  have hE : Measurable E := measurable_pi_lambda _ fun n => (continuousNoise_eval (d n)).measurable
  have hEinj : Injective E := fun f g h =>
    ContinuousMap.coe_injective ((TopologicalSpace.denseRange_denseSeq S).equalizer
      f.continuous g.continuous h)
  have hEmb := (hE.measurableEmbedding hEinj).prodMap (.id : MeasurableEmbedding (id : ℝ → ℝ))
  let A (ω : Ω) := E (rest ω)
  let μ : Measure (ℕ → ℂ) := P.map A
  let ν : Measure ℝ := P.map constant
  let η : Measure ((ℕ → ℂ) × ℝ) := P.map (fun ω => (A ω, constant ω))
  have hA : Measurable A := hE.comp hrest
  have hAC : Measurable (fun ω => (A ω, constant ω)) := hA.prodMk hconstant
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hEq : μ.prod ν = η := by
    refine Measure.prod_eq_generateFrom
      (C := measurableCylinders (fun _ : ℕ => ℂ)) (D := {s : Set ℝ | MeasurableSet s})
      generateFrom_measurableCylinders MeasurableSpace.generateFrom_measurableSet
      isPiSystem_measurableCylinders MeasurableSpace.isPiSystem_measurableSet
      ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, fun _ => measure_lt_top _ _,
        Set.iUnion_const _⟩
      ν.toFiniteSpanningSetsIn ?_
    intro S hS T hT
    obtain ⟨j, S', hS', rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (ℕ → ℂ) → (j → ℂ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)
    have hrp : Measurable (Prod.map j.restrict (id : ℝ → ℝ)) := hr.prodMap measurable_id
    have hj : (Prod.map j.restrict (id : ℝ → ℝ)) ⁻¹' (S' ×ˢ T) =
        cylinder (α := fun _ : ℕ => ℂ) j S' ×ˢ T := by
      ext p
      rfl
    rw [← hj, ← Measure.map_apply hrp (hS'.prod hT)]
    rw [cylinder, ← Measure.map_apply hr hS']
    dsimp only [η, μ, ν]
    rw [Measure.map_map hrp hAC, Measure.map_map hr hA]
    change (P.map (fun ω => ((fun i : j => rest ω (d i)), constant ω))) (S' ×ˢ T) =
      (P.map (fun (ω : Ω) (i : j) => rest ω (d i))) S' * (P.map constant) T
    rw [hFinite j (fun i => d i)]
    exact Measure.prod_prod S' T
  have hEq' : (P.map (fun ω => (rest ω, constant ω))).map (Prod.map E id) =
      ((P.map rest).prod (P.map constant)).map (Prod.map E id) := by
    rw [Measure.map_map hEmb.measurable (hrest.prodMk hconstant),
      ← Measure.map_prod_map _ _ hE measurable_id, Measure.map_id, Measure.map_map hE hrest]
    exact hEq.symm
  ext S hS
  have h := congrArg (fun m : Measure ((ℕ → ℂ) × ℝ) => m ((Prod.map E id) '' S)) hEq'
  simpa only [hEmb.map_apply, hEmb.injective.preimage_image] using h

/-- Every continuous version of a field tested against the orthogonal
complement of the constant mode is independent of that mode. -/
theorem whiteNoise_orthogonal_continuous_prod
    {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [Nonempty S] [SecondCountableTopology S]
    [MeasurableSpace C(S, ℂ)] [BorelSpace C(S, ℂ)] [StandardBorelSpace C(S, ℂ)]
    (W : WhiteNoiseLaw ρ P)
    (c : Lp ℝ 2 ρ) (f : S → Lp ℝ 2 ρ) (rest : Ω → C(S, ℂ))
    (hrest : Measurable rest)
    (hRestVer : ∀ x, (fun ω => rest ω x) =ᵐ[P] fun ω => (W.evaluate (f x) ω : ℂ))
    (hOrth : ∀ x, ⟪f x, c⟫_ℝ = 0) :
    P.map (fun ω => (rest ω, W.evaluate c ω)) =
      (P.map rest).prod (P.map (W.evaluate c)) := by
  apply continuousNoise_map_prod_of_finite rest (W.evaluate c) hrest (W.measurable_evaluate c)
  intro I _ x
  let a (ω : Ω) (i : I) := W.evaluate (f (x i)) ω
  let b := W.evaluate c
  let cast (u : I → ℝ) (i : I) : ℂ := u i
  have hCast : Measurable cast := measurable_pi_lambda _ fun i =>
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)
  have hbm : Measurable b := W.measurable_evaluate c
  have ham : Measurable a := measurable_pi_lambda _ fun i => W.measurable_evaluate (f (x i))
  have hLaw := whiteNoise_orthogonal_finite_prod W (fun i => f (x i)) c (fun i => hOrth (x i))
  change P.map (fun ω => (a ω,b ω)) = (P.map a).prod (P.map b) at hLaw
  have h := congrArg (Measure.map (Prod.map cast (id : ℝ → ℝ))) hLaw
  rw [Measure.map_map (hCast.prodMap measurable_id) (ham.prodMk hbm),
    ← Measure.map_prod_map _ _ hCast measurable_id, Measure.map_id, Measure.map_map hCast ham] at h
  have hCoord : (fun ω i => rest ω (x i)) =ᵐ[P] cast ∘ a := by
    filter_upwards [ae_all_iff.2 (fun i : I => hRestVer (x i))] with ω hω
    exact funext hω
  have hPair : (fun ω => ((fun i => rest ω (x i)), b ω)) =ᵐ[P]
      Prod.map cast id ∘ (fun ω => (a ω,b ω)) :=
    hCoord.mono fun ω hω => Prod.ext hω rfl
  rw [Measure.map_congr hPair, Measure.map_congr hCoord]
  exact h

theorem unitTorusConstant_inner_microscopicNoiseTest
    {ε R B : ℝ} {φ : Coordinates 4 → ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hφ : ContDiff ℝ 1 φ)
    (hSupport : ∀ z, R < ‖z‖ → φ z = 0) (hBound : ∀ z, |φ z| ≤ B)
    (hMass : ∫ z, φ z = 1) (x : UnitTorus) :
    ⟪torusConstantNoiseTest 1, microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x⟫_ℝ =
      1 := by
  have hDil : ContDiff ℝ 1 (realMollifierDilation4 ε φ) :=
    contDiff_const.mul (hφ.comp (contDiff_const.smul contDiff_id))
  have hDilSupport := realMollifierDilation4_support hε hSupport
  have hCompact : HasCompactSupport (realMollifierDilation4 ε φ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coordinates 4) (ε * R))
    intro z hz
    by_contra hn
    have hfar : ε * R < ‖z‖ := lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn)
    exact hz (hDilSupport z hfar)
  dsimp only [microscopicNoiseTest]
  rw [torusConstantNoiseTest_inner_mollifier, torusRealMollifier_integral le_rfl (mul_nonneg hε.le hR)
    _ hDil.continuous.measurable (hDil.continuous.integrable_of_hasCompactSupport hCompact) hDilSupport,
    realMollifierDilation4_integral hε, hMass]
  norm_num

/-- A Borel realization of the real resolvent exists almost surely for every
actual smooth, normalized mollification of the given torus white noise. -/
theorem ae_fixedMassInverseVersion_microscopicNoise
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m strength ε counterterm R B : ℝ} (hm : 0 < m) (hstrength : 0 < strength)
    (hε : 0 < ε) (hε₁ : ε < 1) (hR : 0 ≤ R) {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hSupport : ∀ z, R < ‖z‖ → φ z = 0)
    (hBound : ∀ z, |φ z| ≤ B) (hMass : ∫ z, φ z = 1)
    (ξ : Ω → C(UnitTorus, ℂ)) (hξm : Measurable ξ)
    (hξReal : ∀ ω x, (ξ ω x).im = 0)
    (hξVer : ∀ x, (fun ω => ξ ω x) =ᵐ[P] fun ω =>
      (W.evaluate (microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x) ω : ℂ)) :
    ∀ᵐ ω ∂P, IsDomainInverse (fixedMassOperator m strength ε counterterm (ξ ω))
      (fixedMassInverseVersion m hm strength ε counterterm (ξ ω)) := by
  let c := torusConstantNoiseTest 1
  let z := W.evaluate c
  let rest (ω : Ω) := ξ ω - ContinuousMap.const UnitTorus (z ω : ℂ)
  let f (x : UnitTorus) := microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x - c
  have hZ : Measurable z := W.measurable_evaluate c
  have hRest : Measurable rest := by
    have hSub : Continuous (fun p : C(UnitTorus, ℂ) × ℝ =>
        p.1 - ContinuousMap.const UnitTorus (p.2 : ℂ)) :=
      continuous_fst.sub (continuous_unitTorusConstantNoise.comp continuous_snd)
    exact hSub.measurable.comp (hξm.prodMk hZ)
  have hReal (ω : Ω) (x : UnitTorus) : conj (rest ω x) = rest ω x := by
    apply Complex.ext
    · simp [rest]
    · simp [rest, hξReal]
  have hRealSet : MeasurableSet {U : C(UnitTorus, ℂ) | ∀ x, conj (U x) = U x} := by
    refine IsClosed.measurableSet ?_
    rw [show {U : C(UnitTorus, ℂ) | ∀ x, conj (U x) = U x} =
      ⋂ x : UnitTorus, {U : C(UnitTorus, ℂ) | conj (U x) = U x} by ext U; simp]
    exact isClosed_iInter fun x => isClosed_eq
      (Complex.continuous_conj.comp (continuousNoise_eval x)) (continuousNoise_eval x)
  have hRealMap : ∀ᵐ U ∂P.map rest, ∀ x, conj (U x) = U x :=
    (ae_map_iff hRest.aemeasurable hRealSet).2 (Eventually.of_forall hReal)
  have hc : ‖c‖ = 1 := by
    have h := torusConstantNoiseTest_inner_self (L := 1)
    change ⟪c,c⟫_ℝ = 1 at h
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg c]
  have hVer (x : UnitTorus) :
      (fun ω => rest ω x) =ᵐ[P] fun ω => (W.evaluate (f x) ω : ℂ) := by
    filter_upwards [hξVer x, W.ae_evaluate_sub
      (microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x) c] with ω hv he
    change ξ ω x = _ at hv
    simp only [rest, ContinuousMap.sub_apply, ContinuousMap.const_apply, hv, z, ← Complex.ofReal_sub]
    exact congrArg Complex.ofReal he
  have ho (x : UnitTorus) : ⟪f x,c⟫_ℝ = 0 := by
    have hp : ⟪microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x,c⟫_ℝ = 1 :=
      (real_inner_comm _ _).trans
        (unitTorusConstant_inner_microscopicNoiseTest hε hR hφ hSupport hBound hMass x)
    change ⟪microscopicNoiseTest hε hR hφ.continuous.measurable hSupport hBound x - c,c⟫_ℝ = 0
    rw [inner_sub_left, hp, real_inner_self_eq_norm_sq, hc, one_pow, sub_self]
  have hJoint := whiteNoise_orthogonal_continuous_prod W c f rest hRest hVer ho
  rw [whiteNoise_eval_unitLaw W c hc] at hJoint
  filter_upwards [ae_fixedMassInverseVersion_of_independent_constant hRest.aemeasurable hZ.aemeasurable
    hJoint hRealMap hm hstrength hε hε₁ (counterterm := counterterm)] with ω hω
  have hAdd : rest ω + ContinuousMap.const UnitTorus (z ω : ℂ) = ξ ω := sub_add_cancel _ _
  rwa [hAdd] at hω

end FixedMass
