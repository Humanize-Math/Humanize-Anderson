import PAM4D.DiagramFubini

/-!
# White-noise integration by parts with a marked observation

The marked observation can be any physical `L²` test, including the
normalized constant mode. The proof uses the common finite Gaussian law.
-/

open Finset MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section
namespace PAM4D

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} {P : Measure Ω}

/-- A white-noise observation pairs with one of the marked factors in the
actual product. This formulation also covers repeated observations. -/
theorem WhiteNoiseLaw.integral_marked_product (W : WhiteNoiseLaw ν P)
    {I : Type} [Fintype I] [DecidableEq I] (v : Lp ℝ 2 ν) (f : I → Lp ℝ 2 ν) (s : Finset I) :
    (∫ ω, W.evaluate v ω * ∏ i ∈ s, W.evaluate (f i) ω ∂P) =
      ∑ i ∈ s, ⟪v, f i⟫_ℝ * (∫ ω, ∏ j ∈ s.erase i, W.evaluate (f j) ω ∂P) := by
  let F : Option I → Lp ℝ 2 ν := fun i ↦ i.elim v f
  obtain ⟨d,a,hLaw,hCov⟩ := W.finiteLaw F
  let Y (ω : Ω) (i : Option I) := W.evaluate (F i) ω
  let Z (x : Fin d → ℝ) (i : Option I) := ∑ j : Fin d, a i j * x j
  have hY : Measurable Y := measurable_pi_lambda _ fun i ↦ W.measurable_evaluate (F i)
  have hZ : Measurable Z := by unfold Z; fun_prop
  have transfer (G : (Option I → ℝ) → ℝ) (hG : Measurable G) :
      (∫ ω, G (Y ω) ∂P) = ∫ x, G (Z x) ∂uvGaussianArray := by
    rw [← integral_map hY.aemeasurable hG.aestronglyMeasurable, hLaw,
      integral_map hZ.aemeasurable hG.aestronglyMeasurable]
  let test (r : Finset I) (y : Option I → ℝ) := ∏ j ∈ r, y (some j)
  have htest (r : Finset I) : Measurable (test r) := by unfold test; fun_prop
  have hMarked (y : Option I → ℝ) : Measurable (fun y : Option I → ℝ ↦ y none * test s y) :=
    (measurable_pi_apply none).mul (htest s)
  have hmain := transfer (fun y ↦ y none * test s y) (hMarked (fun _ ↦ 0))
  change (∫ ω, W.evaluate v ω * ∏ i ∈ s, W.evaluate (f i) ω ∂P) =
    ∫ x, (∑ j, a none j * x j) * ∏ i ∈ s, ∑ j, a (some i) j * x j ∂uvGaussianArray at hmain
  rw [hmain]
  have hRec := uvGaussianLinear_Wick_recurrence (a none) (fun i : I ↦ a (some i)) s
  change (∫ x, MvPolynomial.eval x (uvGaussianLinear (a none) * ∏ i ∈ s, uvGaussianLinear (a (some i))) ∂uvGaussianArray) =
    ∑ i ∈ s, (∑ j, a none j * a (some i) j) *
      (∫ x, MvPolynomial.eval x (∏ j ∈ s.erase i, uvGaussianLinear (a (some j))) ∂uvGaussianArray) at hRec
  simp only [map_mul, map_prod, uvGaussianLinear, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, hCov] at hRec
  change (∫ x, (∑ j, a none j * x j) * ∏ i ∈ s, ∑ j, a (some i) j * x j ∂uvGaussianArray) = _ at hRec
  rw [hRec]
  apply sum_congr rfl
  intro i _
  rw [← transfer (test (s.erase i)) (htest _)]
  rfl

theorem WhiteNoiseLaw.integral_product_pair (W : WhiteNoiseLaw ν P) (v f : Lp ℝ 2 ν)
    [IsProbabilityMeasure P] : (∫ ω, W.evaluate v ω * W.evaluate f ω ∂P) = ⟪v, f⟫_ℝ := by
  simpa [Measure.real_def] using W.integral_marked_product v (fun _ : Unit ↦ f) {()}

section ConstantMode

variable {L : ℝ} [Fact (0 < L)]

local instance wardTorusVolumeNegInvariant : (volume : Measure (PAMTorus L)).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

/-- The unit-normalized constant white-noise test on the physical torus. -/
def torusConstantNoiseTest (L : ℝ) [Fact (0 < L)] : Lp ℝ 2 (volume : Measure (PAMTorus L)) :=
  mollifierNoiseTest (φ := fun _ ↦ L⁻¹ ^ 2) measurable_const (fun _ ↦ (abs_of_nonneg (sq_nonneg _)).le) 0

theorem torusConstantNoiseTest_coe :
    (⇑(torusConstantNoiseTest L)) =ᵐ[volume] (fun _ ↦ L⁻¹ ^ 2) := by
  unfold torusConstantNoiseTest
  exact mollifierNoiseTest_coeFn _ _ _

theorem torusConstantNoiseTest_inner_mollifier {φ : PAMTorus L → ℝ} {B : ℝ}
    (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B) (x : PAMTorus L) :
    ⟪torusConstantNoiseTest L, mollifierNoiseTest hφ hB x⟫_ℝ = L⁻¹ ^ 2 * ∫ y, φ y := by
  rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
  calc
    _ = ∫ y, L⁻¹ ^ 2 * φ (x - y) := by
      apply integral_congr_ae
      filter_upwards [torusConstantNoiseTest_coe (L := L), mollifierNoiseTest_coeFn hφ hB x] with y h₁ h₂
      rw [h₁,h₂, real_inner_comm]
      rfl
    _ = _ := integral_sub_left_eq_self (fun y ↦ L⁻¹ ^ 2 * φ y) volume x

/-- Pair the actual normalized constant noise with a product of the
mollified field on a common sample. Each contraction has the same `L⁻²` factor. -/
theorem torusConstantNoise_marked_mollifiedProduct
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} {B : ℝ} (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B) (hMass : ∫ y, φ y = 1)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    {I : Type} [Fintype I] [DecidableEq I] (x : I → PAMTorus L) (S : Finset I) :
    (∫ ω, W.evaluate (torusConstantNoiseTest L) ω * ∏ i ∈ S, ξ (x i) ω ∂P) =
      L⁻¹ ^ 2 * ∑ i ∈ S, (∫ ω, ∏ j ∈ S.erase i, ξ (x j) ω ∂P) := by
  have hVersion : ∀ᵐ ω ∂P, ∀ i, ξ (x i) ω = W.evaluate (mollifierNoiseTest hφ hB (x i)) ω :=
    ae_all_iff.mpr (fun i ↦ hξ (x i))
  have hProd (S : Finset I) :
      (fun ω ↦ ∏ i ∈ S, ξ (x i) ω) =ᵐ[P] fun ω ↦ ∏ i ∈ S, W.evaluate (mollifierNoiseTest hφ hB (x i)) ω := by
    filter_upwards [hVersion] with ω hω
    exact prod_congr rfl fun i _ ↦ hω i
  have hm : (fun ω ↦ W.evaluate (torusConstantNoiseTest L) ω * ∏ i ∈ S, ξ (x i) ω) =ᵐ[P]
      (fun ω ↦ W.evaluate (torusConstantNoiseTest L) ω * ∏ i ∈ S,
        W.evaluate (mollifierNoiseTest hφ hB (x i)) ω) := by
    filter_upwards [hProd S] with ω hω
    rw [hω]
  have hMarked := W.integral_marked_product (I := I) (torusConstantNoiseTest L)
    (fun i ↦ mollifierNoiseTest hφ hB (x i)) S
  refine (integral_congr_ae hm).trans (hMarked.trans ?_)
  simp_rw [torusConstantNoiseTest_inner_mollifier, hMass, mul_one, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_congr_ae (hProd (S.erase i))]

/-- White-noise integration by parts for an actual spatially integrated
insertion word. The sum on the right deletes each noisy factor once. -/
theorem torusConstantNoise_marked_mollifiedPath_integrable_identity [IsProbabilityMeasure P]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [SFinite μ]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} {B : ℝ} (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B) (hMass : ∫ y, φ y = 1)
    (ξ : PAMTorus L → Ω → ℝ) (hξm : Measurable (Function.uncurry ξ))
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    {I : Type} [Fintype I] [LinearOrder I] (x : I → Z → PAMTorus L) (hx : ∀ i, Measurable (x i))
    (S : Finset I) (a : Z → ℂ) (ha : Measurable a) (haI : Integrable a μ) :
    Integrable (fun ω ↦ (W.evaluate (torusConstantNoiseTest L) ω : ℂ) *
      (∫ z, a z * ((∏ i ∈ S, ξ (x i z) ω : ℝ) : ℂ) ∂μ)) P ∧
    (∫ ω, (W.evaluate (torusConstantNoiseTest L) ω : ℂ) *
        (∫ z, a z * ((∏ i ∈ S, ξ (x i z) ω : ℝ) : ℂ) ∂μ) ∂P) =
      (L⁻¹ ^ 2 : ℝ) * ∑ i ∈ S,
        (∫ ω, ∫ z, a z * ((∏ j ∈ S.erase i, ξ (x j z) ω : ℝ) : ℂ) ∂μ ∂P) := by
  classical
  let e := torusConstantNoiseTest L
  let Y (i : Option I) (z : Z) (ω : Ω) : ℝ := i.elim (W.evaluate e ω) (fun j ↦ ξ (x j z) ω)
  let T : Finset (Option I) := insert none (S.image some)
  let v : ℝ := ∫ y, φ (-y) * φ (-y)
  let C₁ := (uvPairingCount T.card : ℝ) * ⟪e,e⟫_ℝ ^ T.card
  let C₂ := (uvPairingCount T.card : ℝ) * v ^ T.card
  have hEven (n : ℕ) (x₀ : PAMTorus L) :
      (fun ω ↦ |ξ x₀ ω| ^ (2 * n)) =ᵐ[P]
        (fun ω ↦ |W.evaluate (mollifierNoiseTest hφ hB x₀) ω| ^ (2 * n)) :=
    (hξ x₀).fun_comp (fun a : ℝ ↦ |a| ^ (2 * n))
  have hY (i : Option I) : Measurable (Function.uncurry (Y i)) := by
    cases i with
    | none => exact (W.measurable_evaluate e).comp measurable_snd
    | some j => exact hξm.comp (((hx j).comp measurable_fst).prodMk measurable_snd)
  have hInt (z : Z) (i : Option I) : Integrable (fun ω ↦ |Y i z ω| ^ (2 * T.card)) P := by
    cases i with
    | none => exact W.integrable_even_abs e T.card
    | some j =>
      exact (W.integrable_even_abs (mollifierNoiseTest hφ hB (x j z)) T.card).congr
        ((hξ (x j z)).fun_comp (fun a : ℝ ↦ |a| ^ (2 * T.card))).symm
  have hMom (z : Z) (i : Option I) : (∫ ω, |Y i z ω| ^ (2 * T.card) ∂P) ≤ max C₁ C₂ := by
    cases i with
    | none => change (∫ ω, |W.evaluate e ω| ^ (2 * T.card) ∂P) ≤ _; rw [W.integral_even_abs]; exact le_max_left _ _
    | some j =>
      change (∫ ω, |ξ (x j z) ω| ^ (2 * T.card) ∂P) ≤ _
      rw [integral_congr_ae (hEven T.card (x j z)), W.integral_even_abs, diagram_mollifier_variance]
      exact le_max_right _ _
  have hT (z : Z) (ω : Ω) : ∏ i ∈ T, Y i z ω = W.evaluate e ω * ∏ j ∈ S, ξ (x j z) ω := by
    rw [show T = insert none (S.image some) from rfl, prod_insert (by simp),
      prod_image (show Set.InjOn (some : I → Option I) S from fun _ _ _ _ h ↦ Option.some.inj h)]
    rfl
  obtain ⟨hJoint, hL⟩ := diagramPath_expectation_fubini P μ T a ha haI Y (max C₁ C₂)
    (fun i _ ↦ hY i) (fun z i _ ↦ hInt z i) (fun z i _ ↦ hMom z i)
  have hMarkInt : Integrable (fun ω ↦ (W.evaluate e ω : ℂ) *
      (∫ z, a z * ((∏ i ∈ S, ξ (x i z) ω : ℝ) : ℂ) ∂μ)) P := by
    refine hJoint.integral_prod_right.congr (.of_forall fun ω ↦ ?_)
    simp_rw [hT, Complex.ofReal_mul, ← integral_const_mul, mul_left_comm ((W.evaluate e ω) : ℂ)]
  refine ⟨hMarkInt, ?_⟩
  simp_rw [hT, Complex.ofReal_mul] at hL
  have hLeft : (∫ ω, (W.evaluate e ω : ℂ) *
      (∫ z, a z * ((∏ i ∈ S, ξ (x i z) ω : ℝ) : ℂ) ∂μ) ∂P) =
      ∫ z, a z * ((∫ ω, W.evaluate e ω * ∏ i ∈ S, ξ (x i z) ω ∂P : ℝ) : ℂ) ∂μ := by
    simp_rw [← integral_const_mul, mul_left_comm ((W.evaluate e _) : ℂ)]
    simpa only [e, mul_assoc] using hL
  let G (i : I) (z : Z) : ℂ := a z * ((∫ ω, ∏ j ∈ S.erase i, ξ (x j z) ω ∂P : ℝ) : ℂ)
  have hR (i : I) := diagramPath_expectation_fubini P μ (S.erase i) a ha haI
    (fun j z ↦ ξ (x j z)) ((uvPairingCount (S.erase i).card : ℝ) * v ^ (S.erase i).card)
    (fun j _ ↦ hξm.comp (((hx j).comp measurable_fst).prodMk measurable_snd))
    (fun z j _ ↦ (W.integrable_even_abs (mollifierNoiseTest hφ hB (x j z)) _).congr
      (hEven (S.erase i).card (x j z)).symm)
    (fun z j _ ↦ by
      dsimp only
      rw [integral_congr_ae (hEven (S.erase i).card (x j z)), W.integral_even_abs, diagram_mollifier_variance])
  have hI (i : I) : Integrable (G i) μ := by
    have h := (hR i).1.integral_prod_left
    simpa only [G, integral_const_mul, integral_complex_ofReal] using h
  have hMarked (z : Z) := torusConstantNoise_marked_mollifiedProduct W hφ hB hMass ξ hξ (fun i ↦ x i z) S
  rw [hLeft]
  simp_rw [e, hMarked, Complex.ofReal_mul, Complex.ofReal_sum]
  change (∫ z, a z * ((L⁻¹ ^ 2 : ℝ) * ∑ i ∈ S, ((∫ ω, ∏ j ∈ S.erase i, ξ (x j z) ω ∂P : ℝ) : ℂ)) ∂μ) = _
  have hFold (z : Z) : a z * (((L⁻¹ ^ 2 : ℝ) : ℂ) *
      ∑ i ∈ S, ((∫ ω, ∏ j ∈ S.erase i, ξ (x j z) ω ∂P : ℝ) : ℂ)) =
      ((L⁻¹ ^ 2 : ℝ) : ℂ) * ∑ i ∈ S, G i z := by
    dsimp only [G]
    rw [← Finset.mul_sum]
    ring
  simp_rw [hFold]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ ↦ hI i)]
  exact congrArg (((L⁻¹ ^ 2 : ℝ) : ℂ) * ·) (sum_congr rfl fun i _ ↦ (hR i).2.symm)

/-- White-noise integration by parts on a spatially integrated word. -/
theorem torusConstantNoise_marked_mollifiedPath [IsProbabilityMeasure P]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [SFinite μ]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} {B : ℝ} (hφ : Measurable φ) (hB : ∀ x, |φ x| ≤ B) (hMass : ∫ y, φ y = 1)
    (ξ : PAMTorus L → Ω → ℝ) (hξm : Measurable (Function.uncurry ξ))
    (hξ : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    {I : Type} [Fintype I] [LinearOrder I] (x : I → Z → PAMTorus L) (hx : ∀ i, Measurable (x i))
    (S : Finset I) (a : Z → ℂ) (ha : Measurable a) (haI : Integrable a μ) :
    (∫ ω, (W.evaluate (torusConstantNoiseTest L) ω : ℂ) *
        (∫ z, a z * ((∏ i ∈ S, ξ (x i z) ω : ℝ) : ℂ) ∂μ) ∂P) =
      (L⁻¹ ^ 2 : ℝ) * ∑ i ∈ S,
        (∫ ω, ∫ z, a z * ((∏ j ∈ S.erase i, ξ (x j z) ω : ℝ) : ℂ) ∂μ ∂P) :=
  (torusConstantNoise_marked_mollifiedPath_integrable_identity μ W hφ hB hMass ξ hξm hξ x hx S a ha haI).2

end ConstantMode

end PAM4D
