import PAM4D.TorusGaussianRealTime
import PAM4D.PeriodLiftDistribution

/-! The fixed-torus Gaussian cutoff uses the same angular H⁻⁷
coordinates as the numerical operator kernel after restoring the
physical Haar normalization and the second-endpoint sign. -/

open Function MeasureTheory Set
open scoped BigOperators ENNReal SchwartzMap InnerProductSpace

noncomputable section

namespace PAM4D

def torusRealTimeCompactEquiv : TorusResidualFrequency ≃ᵐ TorusRealTimeFrequency :=
  (MeasurableEquiv.refl ℝ).prodCongr
    ⟨periodLiftOperatorGridEquiv,measurable_of_countable _,measurable_of_countable _⟩

@[simp] theorem torusRealTimeCompactEquiv_apply (σ : ℝ) (k l : Grid 4) :
    torusRealTimeCompactEquiv (σ,(k,l)) = (σ,periodLiftOperatorGrid k l) := rfl

theorem torusRealTimeCompactEquiv_measurePreserving :
    MeasurePreserving torusRealTimeCompactEquiv torusResidualFrequencyMeasure torusRealTimeFrequencyMeasure := by
  let e : (Grid 4 × Grid 4) ≃ᵐ Grid 8 :=
    ⟨periodLiftOperatorGridEquiv,measurable_of_countable _,measurable_of_countable _⟩
  have h : MeasurePreserving e Measure.count Measure.count := by
    refine ⟨e.measurable,?_⟩
    ext s hs
    rw [Measure.map_apply e.measurable hs, ← lintegral_indicator_one (e.measurable hs),
      ← lintegral_indicator_one hs, lintegral_count, lintegral_count]
    have hI (k : Grid 4 × Grid 4) : (e ⁻¹' s).indicator (1 : (Grid 4 × Grid 4) → ℝ≥0∞) k =
        s.indicator (1 : Grid 8 → ℝ≥0∞) (e k) := by
      by_cases hk : e k ∈ s <;> simp [hk]
    simp_rw [hI]
    exact e.toEquiv.tsum_eq _
  exact (MeasurePreserving.id volume).prod h

private def torusImaginaryInjection : ℝ →L[ℝ] ℂ :=
  (show ℝ →ₗ[ℝ] ℂ from
    { toFun := fun q => (q : ℂ) * Complex.I
      map_add' := fun x y => by push_cast; ring
      map_smul' := fun c x => by simp only [RingHom.id_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring }).mkContinuous
    1 (fun r => by simp [norm_mul])

private def torusRealTimeCompactReindex :
    TorusRealTimeH7Part →L[ℝ] Lp ℝ 2 torusResidualFrequencyMeasure :=
  (Lp.compMeasurePreservingₗᵢ ℝ torusRealTimeCompactEquiv
    torusRealTimeCompactEquiv_measurePreserving).toContinuousLinearMap

def torusRealTimeToCompactH7 (L : ℝ) : (Bool → TorusRealTimeH7Part) →L[ℝ] CompactTimeH7 :=
  (L⁻¹ ^ (4 : ℕ)) •
    (((Complex.ofRealCLM.compLpL (p := 2) (μ := torusResidualFrequencyMeasure)).comp
        torusRealTimeCompactReindex).comp (ContinuousLinearMap.proj false) +
      ((torusImaginaryInjection.compLpL (p := 2) (μ := torusResidualFrequencyMeasure)).comp
        torusRealTimeCompactReindex).comp (ContinuousLinearMap.proj true))

theorem torusRealTimeToCompactH7_coe (L : ℝ) (X : Bool → TorusRealTimeH7Part) :
    ⇑(torusRealTimeToCompactH7 L X) =ᵐ[torusResidualFrequencyMeasure] fun z =>
      (L⁻¹ ^ (4 : ℕ) : ℂ) *
        (((X false) (torusRealTimeCompactEquiv z) : ℂ) +
          ((X true) (torusRealTimeCompactEquiv z) : ℂ) * Complex.I) := by
  let r (im : Bool) := torusRealTimeCompactReindex (X im)
  let re := Complex.ofRealCLM.compLp (r false)
  let im := torusImaginaryInjection.compLp (r true)
  have hr (i : Bool) : ⇑(r i) =ᵐ[torusResidualFrequencyMeasure] (X i) ∘ torusRealTimeCompactEquiv :=
    Lp.coeFn_compMeasurePreserving (X i) torusRealTimeCompactEquiv_measurePreserving
  filter_upwards [Lp.coeFn_smul (L⁻¹ ^ (4 : ℕ)) (re+im), Lp.coeFn_add re im,
    Complex.ofRealCLM.coeFn_compLp (r false),torusImaginaryInjection.coeFn_compLp (r true),
    hr false,hr true] with z hScale hAdd hRe hIm h₁ h₂
  rw [show (torusRealTimeToCompactH7 L X) z = _ from hScale,Pi.smul_apply,hAdd,Pi.add_apply,hRe,hIm]
  change (L⁻¹ ^ (4 : ℕ)) • ((r false z : ℂ) + (r true z : ℂ)*Complex.I) = _
  rw [show r false z = (X false) (torusRealTimeCompactEquiv z) from h₁,
    show r true z = (X true) (torusRealTimeCompactEquiv z) from h₂,Complex.real_smul]
  push_cast
  rfl

theorem torusRealTimeToCompactH7_measurable (L : ℝ) :
    @Measurable (Bool → TorusRealTimeH7Part) CompactTimeH7 _ (borel _) (torusRealTimeToCompactH7 L) := by
  letI : MeasurableSpace CompactTimeH7 := borel _
  letI : BorelSpace CompactTimeH7 := ⟨rfl⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : SFinite torusRealTimeFrequencyMeasure := by unfold torusRealTimeFrequencyMeasure; infer_instance
  letI : SecondCountableTopology TorusRealTimeH7Part := inferInstance
  letI : BorelSpace (Bool → TorusRealTimeH7Part) := Pi.borelSpace
  exact (torusRealTimeToCompactH7 L).continuous.measurable

theorem torusRealTimeGaussianToCompact_ae_coordinate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (L : ℝ) {Z : Bool → TorusRealTimeFrequency × Ω → ℝ}
    {H : Ω → Bool → TorusRealTimeH7Part}
    (hH : ∀ᵐ ω ∂P, ∀ im, (⇑(H ω im)) =ᵐ[torusRealTimeFrequencyMeasure]
      fun k => torusRealTimeH7Weight L k * Z im (k,ω)) :
    ∀ᵐ ω ∂P, ⇑(torusRealTimeToCompactH7 L (H ω)) =ᵐ[torusResidualFrequencyMeasure] fun z =>
      (L⁻¹ ^ (4 : ℕ) : ℂ) * (torusRealTimeH7Weight L (torusRealTimeCompactEquiv z) : ℂ) *
        (((Z false (torusRealTimeCompactEquiv z,ω) : ℝ) : ℂ) +
          ((Z true (torusRealTimeCompactEquiv z,ω) : ℝ) : ℂ) * Complex.I) := by
  filter_upwards [hH] with ω hω
  have hEq := torusRealTimeCompactEquiv_measurePreserving.quasiMeasurePreserving
  filter_upwards [torusRealTimeToCompactH7_coe L (H ω),hEq.ae_eq (hω false),hEq.ae_eq (hω true)]
    with z h₀ h₁ h₂
  rw [h₀]
  change (H ω false) (torusRealTimeCompactEquiv z) =
    torusRealTimeH7Weight L (torusRealTimeCompactEquiv z) * Z false (torusRealTimeCompactEquiv z,ω) at h₁
  change (H ω true) (torusRealTimeCompactEquiv z) =
    torusRealTimeH7Weight L (torusRealTimeCompactEquiv z) * Z true (torusRealTimeCompactEquiv z,ω) at h₂
  rw [h₁,h₂]
  push_cast
  ring

theorem exists_torusRealTimeCompactH7 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SFinite P] {L : ℝ} [Fact (0 < L)] (hL : 1 ≤ L)
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {β T B : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (hB₀ : 0 ≤ B)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (hB : ∀ t, |χ t| ≤ B) :
    ∃ (Z : Bool → TorusRealTimeFrequency × Ω → ℝ) (H : Ω → CompactTimeH7),
      (∀ im, Measurable (Z im)) ∧ @Measurable Ω CompactTimeH7 _ (borel _) H ∧
      (∀ im k, (fun ω => Z im (k,ω)) =ᵐ[P] torusRealTimeGaussianFourierPart W hβ hT hB₀ hχ hB im k) ∧
      ∀ᵐ ω ∂P, ⇑(H ω) =ᵐ[torusResidualFrequencyMeasure] fun z =>
        (L⁻¹ ^ (4 : ℕ) : ℂ) * (torusRealTimeH7Weight L (torusRealTimeCompactEquiv z) : ℂ) *
          (((Z false (torusRealTimeCompactEquiv z,ω) : ℝ) : ℂ) +
            ((Z true (torusRealTimeCompactEquiv z,ω) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨Z,H,hZ,hH,hZe,hHe⟩ := exists_torusRealTimeH7 W hβ hT hB₀ hχ hB hL
  letI : MeasurableSpace CompactTimeH7 := borel _
  exact ⟨Z, fun ω => torusRealTimeToCompactH7 L (H ω), hZ,
    (torusRealTimeToCompactH7_measurable L).comp hH, hZe,
    torusRealTimeGaussianToCompact_ae_coordinate L hHe⟩

end PAM4D
