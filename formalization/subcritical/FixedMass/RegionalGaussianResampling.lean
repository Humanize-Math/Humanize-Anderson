import FixedMass.MicroscopicNoiseLocality
import FixedMass.MicroscopicNoiseLawUniqueness

/-! Resampling a Borel complement with an independent white noise copy. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

variable {X Ω Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {ρ : Measure X} {P : Measure Ω} {Q : Measure Ξ}

/-- Take the component of a real white-noise test supported in a Borel set. -/
def whiteNoiseRegionalTest (A : Set X) (hA : MeasurableSet A) (f : Lp ℝ 2 ρ) : Lp ℝ 2 ρ :=
  ((Lp.memLp f).indicator hA).toLp (A.indicator f)

theorem whiteNoiseRegionalTest_coe (A : Set X) (hA : MeasurableSet A) (f : Lp ℝ 2 ρ) :
    ⇑(whiteNoiseRegionalTest A hA f) =ᵐ[ρ] A.indicator f :=
  ((Lp.memLp f).indicator hA).coeFn_toLp

theorem whiteNoiseRegionalTest_eq_self_of_support (A : Set X) (hA : MeasurableSet A) (f : Lp ℝ 2 ρ)
    (hSupp : ∀ᵐ x ∂ρ, x ∉ A → f x = 0) : whiteNoiseRegionalTest A hA f = f := by
  apply Lp.ext
  filter_upwards [whiteNoiseRegionalTest_coe A hA f,hSupp] with x hx hZero
  rw [hx]
  by_cases h : x ∈ A
  · exact indicator_of_mem h _
  · rw [indicator_of_not_mem h,hZero h]

theorem whiteNoiseRegionalTest_add_compl (A : Set X) (hA : MeasurableSet A)
    (f : Lp ℝ 2 ρ) :
    whiteNoiseRegionalTest A hA f + whiteNoiseRegionalTest Aᶜ hA.compl f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (whiteNoiseRegionalTest A hA f)
      (whiteNoiseRegionalTest Aᶜ hA.compl f), whiteNoiseRegionalTest_coe A hA f,
    whiteNoiseRegionalTest_coe Aᶜ hA.compl f] with x hAdd h₁ h₂
  rw [hAdd, Pi.add_apply, h₁, h₂]
  by_cases hx : x ∈ A <;> simp [hx]

private theorem whiteNoiseRegionalTest_inner_compl (A : Set X) (hA : MeasurableSet A)
    (f g : Lp ℝ 2 ρ) :
    ⟪whiteNoiseRegionalTest A hA f, whiteNoiseRegionalTest Aᶜ hA.compl g⟫_ℝ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [whiteNoiseRegionalTest_coe A hA f, whiteNoiseRegionalTest_coe Aᶜ hA.compl g]
    with x h₁ h₂
  rw [h₁,h₂]
  by_cases hx : x ∈ A <;> simp [hx]

private theorem whiteNoiseRegionalTest_gram (A : Set X) (hA : MeasurableSet A)
    (f g : Lp ℝ 2 ρ) :
    ⟪whiteNoiseRegionalTest A hA f, whiteNoiseRegionalTest A hA g⟫_ℝ +
      ⟪whiteNoiseRegionalTest Aᶜ hA.compl f, whiteNoiseRegionalTest Aᶜ hA.compl g⟫_ℝ = ⟪f,g⟫_ℝ := by
  have hCross : ⟪whiteNoiseRegionalTest Aᶜ hA.compl f, whiteNoiseRegionalTest A hA g⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact whiteNoiseRegionalTest_inner_compl A hA g f
  conv_rhs =>
    rw [← whiteNoiseRegionalTest_add_compl A hA f, ← whiteNoiseRegionalTest_add_compl A hA g]
  simp only [inner_add_left, inner_add_right, whiteNoiseRegionalTest_inner_compl, hCross,
    add_zero, zero_add]

private theorem mergeFiniteGaussianArrays {d e : ℕ} :
    MeasurePreserving (fun p : (Fin d → ℝ) × (Fin e → ℝ) ↦
      Sum.elim p.1 p.2 ∘ (finSumFinEquiv : Fin d ⊕ Fin e ≃ Fin (d + e)).symm)
      ((uvGaussianArray (ι := Fin d)).prod (uvGaussianArray (ι := Fin e)))
      (uvGaussianArray (ι := Fin (d + e))) := by
  have h := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin d ⊕ Fin e ↦ uvNormalMeasure)
  have h' := measurePreserving_piCongrLeft (fun _ : Fin (d + e) ↦ uvNormalMeasure)
    (finSumFinEquiv : Fin d ⊕ Fin e ≃ Fin (d + e))
  convert h'.comp h using 1
  funext p j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin d ⊕ Fin e ≃ Fin (d + e)).surjective j
  rw [comp_apply, Equiv.symm_apply_apply, comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases i <;> rfl

private theorem measurable_finiteGaussianLinear {I : Type*} {d : ℕ} (a : I → Fin d → ℝ) :
    Measurable (fun (x : Fin d → ℝ) i ↦ ∑ j, a i j * x j) :=
  measurable_pi_lambda _ fun i ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_const (a := a i j)).mul (measurable_pi_apply j)

/-- Finite joint Gaussian coordinates of sums evaluated on two
independent physical white noises. Their Gram matrices add. -/
theorem whiteNoiseProductFiniteLaw [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q) {I : Type} [Fintype I]
    (f g : I → Lp ℝ 2 ρ) :
    ∃ (d : ℕ) (a : I → Fin d → ℝ),
      (P.prod Q).map (fun p i ↦ W.evaluate (f i) p.1 + V.evaluate (g i) p.2) =
        (uvGaussianArray (ι := Fin d)).map (fun x i ↦ ∑ j : Fin d, a i j*x j) ∧
      ∀ i j, (∑ k : Fin d, a i k*a j k) = ⟪f i,f j⟫_ℝ + ⟪g i,g j⟫_ℝ := by
    classical
    obtain ⟨d,a,ha,hGramA⟩ := W.finiteLaw f
    obtain ⟨e,b,hb,hGramB⟩ := V.finiteLaw g
    let c : Fin d ⊕ Fin e ≃ Fin (d + e) := finSumFinEquiv
    let ab (i) : Fin (d + e) → ℝ := Sum.elim (a i) (b i) ∘ c.symm
    refine ⟨d + e,ab,?_,?_⟩
    · letI : IsProbabilityMeasure (uvGaussianArray (ι := Fin d)) := by
        unfold uvGaussianArray
        infer_instance
      letI : IsProbabilityMeasure (uvGaussianArray (ι := Fin e)) := by
        unfold uvGaussianArray
        infer_instance
      let F (ω : Ω) (i) := W.evaluate (f i) ω
      let G (ω : Ξ) (i) := V.evaluate (g i) ω
      let S (p : (I → ℝ) × (I → ℝ)) i := p.1 i + p.2 i
      have hF : Measurable F := measurable_pi_lambda _ fun _ ↦ W.measurable_evaluate _
      have hG : Measurable G := measurable_pi_lambda _ fun _ ↦ V.measurable_evaluate _
      have hS : Measurable S := measurable_pi_lambda _ fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).add ((measurable_pi_apply i).comp measurable_snd)
      let A₀ (x : Fin d → ℝ) (i) := ∑ j, a i j * x j
      let B₀ (x : Fin e → ℝ) (i) := ∑ j, b i j * x j
      let M (p : (Fin d → ℝ) × (Fin e → ℝ)) := Sum.elim p.1 p.2 ∘ c.symm
      let L₀ (x : Fin (d + e) → ℝ) (i) := ∑ j, ab i j * x j
      have hL₀ : Measurable L₀ := measurable_finiteGaussianLinear ab
      have hM : MeasurePreserving M (uvGaussianArray.prod uvGaussianArray) uvGaussianArray :=
        mergeFiniteGaussianArrays
      have hSch : S ∘ Prod.map A₀ B₀ = L₀ ∘ M := by
        funext x i
        simp only [S, Prod.map_apply, A₀, B₀, L₀, M, ab, comp_apply, Fin.sum_univ_add,
          c, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl,
          Sum.elim_inr]
        rfl
      change (P.prod Q).map (S ∘ Prod.map F G) = uvGaussianArray.map L₀
      rw [← Measure.map_map hS (hF.prodMap hG), ← Measure.map_prod_map _ _ hF hG, ha, hb]
      change ((uvGaussianArray.map A₀).prod (uvGaussianArray.map B₀)).map S = _
      rw [Measure.map_prod_map _ _ (measurable_finiteGaussianLinear a) (measurable_finiteGaussianLinear b),
        Measure.map_map hS ((measurable_finiteGaussianLinear a).prodMap (measurable_finiteGaussianLinear b)),
        hSch, ← Measure.map_map hL₀ hM.measurable, hM.map_eq]
    · intro i j
      rw [Fin.sum_univ_add]
      simp only [ab, comp_apply, c, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inl, Sum.elim_inr, hGramA, hGramB]

/-- Keep the inside evaluations of the first copy and take the outside
evaluations from the independent second copy. The stitched field is
itself white noise with the original covariance. -/
def regionalResampledWhiteNoise [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q) (A : Set X) (hA : MeasurableSet A) :
    WhiteNoiseLaw ρ (P.prod Q) where
  evaluate f p := W.evaluate (whiteNoiseRegionalTest A hA f) p.1 +
    V.evaluate (whiteNoiseRegionalTest Aᶜ hA.compl f) p.2
  measurable_evaluate f := ((W.measurable_evaluate _).comp measurable_fst).add
    ((V.measurable_evaluate _).comp measurable_snd)
  finiteLaw := by
    intro I _ f
    obtain ⟨d,a,hLaw,hGram⟩ := whiteNoiseProductFiniteLaw W V
      (fun i ↦ whiteNoiseRegionalTest A hA (f i)) (fun i ↦ whiteNoiseRegionalTest Aᶜ hA.compl (f i))
    exact ⟨d,a,hLaw,fun i j ↦ (hGram i j).trans (whiteNoiseRegionalTest_gram A hA (f i) (f j))⟩

/-- The stitched white noise agrees with the original on every probe whose
test is supported in the retained region. -/
theorem regionalResampledWhiteNoise_evaluate_inside [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (W : WhiteNoiseLaw ρ P) (V : WhiteNoiseLaw ρ Q) (A : Set X) (hA : MeasurableSet A)
    (f : Lp ℝ 2 ρ) (hf : ∀ᵐ x ∂ρ, x ∉ A → f x = 0) :
    (fun p ↦ (regionalResampledWhiteNoise W V A hA).evaluate f p) =ᵐ[P.prod Q]
      fun p ↦ W.evaluate f p.1 := by
  have hPart : whiteNoiseRegionalTest A hA f = f := by
    exact whiteNoiseRegionalTest_eq_self_of_support A hA f hf
  have hCompl : whiteNoiseRegionalTest Aᶜ hA.compl f = 0 := by
    have h := whiteNoiseRegionalTest_add_compl A hA f
    rw [hPart] at h
    exact add_left_cancel (h.trans (add_zero f).symm)
  have hZero := V.linearIsometry_coeFn (0 : Lp ℝ 2 ρ)
  rw [map_zero] at hZero
  have hV : V.evaluate (0 : Lp ℝ 2 ρ) =ᵐ[Q] (fun _ ↦ 0) :=
    hZero.symm.trans (Lp.coeFn_zero ℝ 2 Q)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hV] with p hp
  change W.evaluate (whiteNoiseRegionalTest A hA f) p.1 +
    V.evaluate (whiteNoiseRegionalTest Aᶜ hA.compl f) p.2 = W.evaluate f p.1
  rw [hPart, hCompl, hp, add_zero]

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Local mollified samples are unchanged throughout the whole retained
ball if the independent replacement is outside its microscopic enlargement. -/
theorem UnitTorusMollifier.sample_eq_after_outsideResampling [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q) {ε : ℝ} (hε : 0 < ε)
    (z : UnitTorus) {R : ℝ} (hR : 0 ≤ R) (A : Set UnitTorus) (hA : MeasurableSet A)
    (hRegion : Metric.closedBall z (R + ε * φ.radius) ⊆ A) :
    ∀ᵐ p ∂P.prod Q, ∀ x ∈ Metric.closedBall z R,
      φ.sample (regionalResampledWhiteNoise W V A hA) ε p x = φ.sample W ε p.1 x := by
  let E := Metric.closedBall z R
  letI : Nonempty E := ⟨⟨z,Metric.mem_closedBall_self hR⟩⟩
  let d := TopologicalSpace.denseSeq E
  let W' := regionalResampledWhiteNoise W V A hA
  have hEval (i : ℕ) :
      (fun p ↦ φ.sample W' ε p (d i).1) =ᵐ[P.prod Q] fun p ↦ φ.sample W ε p.1 (d i).1 := by
    let f := φ.test hε (d i).1
    have hSupp : ∀ᵐ y ∂(volume : Measure UnitTorus), y ∉ A → f y = 0 :=
      (φ.test_zero_outside_enlargedBall hε z R (d i).2).mono
        (fun _ h hh ↦ h (fun hy ↦ hh (hRegion hy)))
    filter_upwards [φ.sample_ae W' hε (d i).1,
      Measure.quasiMeasurePreserving_fst.ae (φ.sample_ae W hε (d i).1),
      regionalResampledWhiteNoise_evaluate_inside W V A hA f hSupp] with p h₁ h₂ h₃
    exact h₁.trans ((congrArg Complex.ofReal h₃).trans h₂.symm)
  filter_upwards [ae_all_iff.2 hEval] with p hp
  have hEq : (fun x : E ↦ φ.sample W' ε p x.1) = fun x : E ↦ φ.sample W ε p.1 x.1 :=
    (TopologicalSpace.denseRange_denseSeq E).equalizer
      ((φ.sample W' ε p).continuous.comp continuous_subtype_val)
      ((φ.sample W ε p.1).continuous.comp continuous_subtype_val) (funext hp)
  exact fun x hx ↦ congrFun hEq (⟨x,hx⟩ : E)

/-- Replacing the outside white noise preserves the full continuous
microscopic law as well as the actual sample on the retained ball. -/
theorem UnitTorusMollifier.law_sample_after_outsideResampling [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q) {ε : ℝ} (hε : 0 < ε)
    (A : Set UnitTorus) (hA : MeasurableSet A) :
    (P.prod Q).map (φ.sample (regionalResampledWhiteNoise W V A hA) ε) = P.map (φ.sample W ε) :=
  φ.law_sample_eq_of_whiteNoiseLaw (regionalResampledWhiteNoise W V A hA) W hε

end FixedMass
