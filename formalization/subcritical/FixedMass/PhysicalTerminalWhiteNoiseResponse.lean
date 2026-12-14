import FixedMass.PhysicalTerminalGaussianRate
import FixedMass.PhysicalMixedVZMoments

/-! Return the terminal mixed Gaussian calculation to the same original white noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalTerminalWhiteNoiseResponse_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def mollifiedGaussianCoordinates (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε : ℝ) (ω : Ω) : C(UnitTorus, ℂ) × ℝ :=
  (unitTorusMollifiedResidual φ W ε ω,W.evaluate (torusConstantNoiseTest 1) ω)

theorem measurable_mollifiedGaussianCoordinates (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (ε : ℝ) :
    Measurable (mollifiedGaussianCoordinates φ W ε) :=
  (measurable_unitTorusMollifiedResidual φ W ε).prodMk (W.measurable_evaluate _)

theorem physicalGaussianScreeningInitial_reindex_mollifiedGaussianCoordinates (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) :
    (physicalGaussianScreeningInitial hB strength ε counterterm).reindex (mollifiedGaussianCoordinates φ W ε)
      (measurable_mollifiedGaussianCoordinates φ W ε) =
      clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) := by
  unfold physicalGaussianScreeningInitial
  rw [clampedScreeningInitial_reindex]
  apply ScreeningPotentialSection.ext_value_bound
  · funext p
    have h := unitTorusMollifiedResidual_add_constant φ W ε p.1
    change (clampedPotential B strength ε (reconstructedGaussianNoise (mollifiedGaussianCoordinates φ W ε p.1)) p.2).re -
        counterterm = (clampedPotential B strength ε (φ.sample W ε p.1) p.2).re - counterterm
    exact congrArg (fun ξ : C(UnitTorus, ℂ) ↦ (clampedPotential B strength ε ξ p.2).re - counterterm) h
  · rfl

theorem physicalGaussianScreening_operator_mollifiedGaussianCoordinates (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {n : ℕ} (q : Fin n → ScreeningRadius)
    {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    (physicalScreeningOnProduct m hm (physicalGaussianScreeningInitial hB strength ε counterterm) q).operator
      (mollifiedGaussianCoordinates φ W ε p.1,p.2) =
      (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q).operator p := by
  let F := mollifiedGaussianCoordinates φ W ε
  have hF := measurable_mollifiedGaussianCoordinates φ W ε
  have h := physicalScreeningOnProduct_reindex m hm (physicalGaussianScreeningInitial hB strength ε counterterm) q F hF
  rw [physicalGaussianScreeningInitial_reindex_mollifiedGaussianCoordinates] at h
  exact ((physicalScreeningOnProduct m hm (physicalGaussianScreeningInitial hB strength ε counterterm) q).operator_reindex
    (Prod.map F id) (hF.prodMap measurable_id) p).symm.trans (congrArg (fun A : ScreeningPotentialSection
      (Ω × (Fin n → UnitTorusCandidate)) ↦ A.operator p) h)

theorem physicalScreeningRareCountOnProduct_mollifiedGaussianCoordinates (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {n : ℕ} (q : Fin n → ScreeningRadius)
    {m B : ℝ} (hm : 0 < m) (K : ℝ≥0) (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (p : Ω × (Fin n → UnitTorusCandidate)) :
    physicalScreeningRareCountOnProduct m hm K (physicalGaussianScreeningInitial hB strength ε counterterm) q
      (mollifiedGaussianCoordinates φ W ε p.1,p.2) =
      physicalScreeningRareCountOnProduct m hm K
        (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q p := by
  let U := physicalGaussianScreeningInitial hB strength ε counterterm
  let V := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
  let F := mollifiedGaussianCoordinates φ W ε
  have hF := measurable_mollifiedGaussianCoordinates φ W ε
  let G := Prod.map F (id : (Fin n → UnitTorusCandidate) → (Fin n → UnitTorusCandidate))
  have hG : Measurable G := hF.prodMap measurable_id
  have h := (physicalScreeningRareCountPath_reindex m hm K (U.reindex Prod.fst measurable_fst)
    (screeningProductSteps q) G hG p).symm
  have hStep : (screeningProductSteps q : List (ScreeningStep ((C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)))).map
      (fun s ↦ s.reindex G hG) = (screeningProductSteps q : List (ScreeningStep (Ω × (Fin n → UnitTorusCandidate)))) := by
    rw [screeningProductSteps, List.map_ofFn, screeningProductSteps]
    rfl
  have hU : (U.reindex Prod.fst measurable_fst).reindex G hG = V.reindex Prod.fst measurable_fst := by
    have hV : U.reindex F hF = V :=
      physicalGaussianScreeningInitial_reindex_mollifiedGaussianCoordinates φ W hB strength ε counterterm
    rw [← hV]
    apply ScreeningPotentialSection.ext_value_bound <;> rfl
  rw [hStep, hU] at h
  exact h

set_option maxHeartbeats 1300000 in
/-- The averaged constant response in the original white-noise experiment,
including the actual microscopic truncation and the full physical rare-count path. -/
theorem abs_integral_physicalWhiteNoiseTerminalConstant_sub_marked_le
    [IsProbabilityMeasure P] {n : ℕ} {m r B strength ε δ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hrm : r ^ 2 * m ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε)
    (hg : coupling strength ε ≠ 0) (hδ : 0 < δ) (counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (hδStages : ∀ i, 0 < (q i).delta)
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm hr δ ((A b).operator t)) :
    let ξ := φ.sample W ε
    let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
    let A := physicalScreeningOnProduct m hm U q
    let ν := physicalScreeningProductLaw P L q
    let τ := r ^ 2
    let hτ := pow_pos hr 2
    let g := coupling strength ε
    let K : ℝ≥0 := ⟨|g|, abs_nonneg _⟩
    let z := W.evaluate (torusConstantNoiseTest 1)
    |(∫ p, z p.1 * physicalTerminalConstantObservation m τ hm hτ A p ∂ν) -
      g * (∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν)| ≤
      (8 * (δ⁻¹) ^ 2 * |g|) * P.real {ω | clampedPotential B strength ε (ξ ω) ≠ rawPotential strength ε (ξ ω)} +
      (2 * (2 * (2 * δ⁻¹ + 1) / τ)) * (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂ν).toReal := by
  intro ξ U A ν τ hτ g K z
  let Rμ := P.map (unitTorusMollifiedResidual φ W ε)
  have hRM : Measurable (unitTorusMollifiedResidual φ W ε) := measurable_unitTorusMollifiedResidual φ W ε
  letI : IsProbabilityMeasure Rμ := isProbabilityMeasure_map hRM.aemeasurable
  let U₀ := physicalGaussianScreeningInitial hB strength ε counterterm
  let A₀ := physicalScreeningOnProduct m hm U₀ q
  let ν₀ := physicalScreeningProductLaw (Rμ.prod (gaussianReal 0 1)) L q
  let G (p : Ω × (Fin n → UnitTorusCandidate)) := (mollifiedGaussianCoordinates φ W ε p.1,p.2)
  have hPres : MeasurePreserving G ν ν₀ := measurePreserving_physicalScreening_gaussianCoordinates φ W hε L q
  have hG : Measurable G := hPres.measurable
  have hOp (p : Ω × (Fin n → UnitTorusCandidate)) : A₀.operator (G p) = A.operator p :=
    physicalGaussianScreening_operator_mollifiedGaussianCoordinates φ W q hm hB strength ε counterterm p
  let F₀ (p : (C(UnitTorus, ℂ) × ℝ) × (Fin n → UnitTorusCandidate)) :=
    p.1.2 * physicalTerminalConstantObservation m τ hm hτ A₀ p
  let J₀ := physicalTerminalConstantMarked m τ hm hτ A₀
  have hF (p : Ω × (Fin n → UnitTorusCandidate)) : F₀ (G p) =
      z p.1 * physicalTerminalConstantObservation m τ hm hτ A p := by
    let f := torusOperatorMode 1 (0 : Grid 4)
    exact congrArg (fun T : UnitTorusOperator ↦ z p.1 * (⟪f, effectivePotential (cutoffGreen m τ hm hτ) T f⟫_ℂ).re) (hOp p)
  have hJ (p : Ω × (Fin n → UnitTorusCandidate)) : J₀ (G p) = physicalTerminalConstantMarked m τ hm hτ A p := by
    let f := torusOperatorMode 1 (0 : Grid 4)
    exact congrArg (fun T : UnitTorusOperator ↦ (⟪f, effectiveMarked (cutoffGreen m τ hm hτ) T f⟫_ℂ).re) (hOp p)
  have hFM : Measurable F₀ := (measurable_snd.comp measurable_fst).mul (measurable_physicalTerminalConstantObservation m τ hm hτ A₀)
  have hJM : Measurable J₀ := measurable_physicalTerminalConstantMarked m τ hm hτ A₀
  have hFInt : (∫ p, F₀ p ∂ν₀) = ∫ p, z p.1 * physicalTerminalConstantObservation m τ hm hτ A p ∂ν := by
    rw [← hPres.map_eq, integral_map hG.aemeasurable hFM.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hF)
  have hJInt : (∫ p, J₀ p ∂ν₀) = ∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν := by
    rw [← hPres.map_eq, integral_map hG.aemeasurable hJM.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hJ)
  let T := physicalGaussianTerminalClip B strength ε (n := n)
  let T₀ : Set Ω := {ω | clampedPotential B strength ε (ξ ω) ≠ rawPotential strength ε (ξ ω)}
  have hT : MeasurableSet T := measurableSet_physicalGaussianTerminalClip hB strength ε n
  have hT₀ : MeasurableSet T₀ := (φ.measurable_sample W ε) (measurableSet_physicalPotentialClipped hB strength ε)
  have hPre : G ⁻¹' T = Prod.fst ⁻¹' T₀ := by
    ext p
    change (clampedPotential B strength ε (reconstructedGaussianNoise (mollifiedGaussianCoordinates φ W ε p.1)) ≠
      rawPotential strength ε (reconstructedGaussianNoise (mollifiedGaussianCoordinates φ W ε p.1))) ↔
      clampedPotential B strength ε (ξ p.1) ≠ rawPotential strength ε (ξ p.1)
    have hξ : reconstructedGaussianNoise (mollifiedGaussianCoordinates φ W ε p.1) = ξ p.1 :=
      unitTorusMollifiedResidual_add_constant φ W ε p.1
    rw [hξ]
  let N := Measure.pi fun i : Fin n ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) :=
    fun _ ↦ inferInstance
  letI : IsProbabilityMeasure N := Measure.pi.instIsProbabilityMeasure _
  have hClip : ν₀.real T = P.real T₀ := by
    have hProj : (ν.map Prod.fst) = P := by
      change (P.prod N).map Prod.fst = P
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [Measure.real_def, Measure.real_def, ← hPres.map_eq, Measure.map_apply hG hT, hPre,
      ← Measure.map_apply measurable_fst hT₀, hProj]
  let R₀ := physicalScreeningRareCountOnProduct m hm K U₀ q
  let R := physicalScreeningRareCountOnProduct m hm K U q
  have hRare : (∫⁻ p, R₀ p ∂ν₀) = ∫⁻ p, R p ∂ν := by
    calc
      _ = ∫⁻ p, R₀ (G p) ∂ν := (hPres.lintegral_comp (measurable_physicalScreeningRareCountOnProduct m hm K U₀ q)).symm
      _ = _ := lintegral_congr fun p ↦ physicalScreeningRareCountOnProduct_mollifiedGaussianCoordinates
        φ W q hm K hB strength ε counterterm p
  have h := abs_integral_physicalGaussianTerminalConstant_sub_marked_le_of_supported_gap hm hr hrm hB hg hδ
    counterterm L q Rμ hδStages hGap
  change |(∫ p, F₀ p ∂ν₀) - g * (∫ p, J₀ p ∂ν₀)| ≤ (8 * (δ⁻¹) ^ 2 * |g|) * ν₀.real T +
    (2 * (2 * (2 * δ⁻¹ + 1) / τ)) * (∫⁻ p, R₀ p ∂ν₀).toReal at h
  rwa [hFInt, hJInt, hClip, hRare] at h

theorem ae_physicalWhiteNoiseTerminal_gap_of_supported_history
    [IsProbabilityMeasure P] {n : ℕ} {m r B strength ε δ : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) (counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm hr δ ((A b).operator t)) :
    let ξ := φ.sample W ε
    let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
    let A := physicalScreeningOnProduct m hm U q
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, physicalScreeningGapAt m hm hr δ (A.operator p) := by
  intro ξ U A
  let Rμ := P.map (unitTorusMollifiedResidual φ W ε)
  have hRM : Measurable (unitTorusMollifiedResidual φ W ε) := measurable_unitTorusMollifiedResidual φ W ε
  letI : IsProbabilityMeasure Rμ := isProbabilityMeasure_map hRM.aemeasurable
  let U₀ := physicalGaussianScreeningInitial hB strength ε counterterm
  let A₀ := physicalScreeningOnProduct m hm U₀ q
  let ν₀ := physicalScreeningProductLaw (Rμ.prod (gaussianReal 0 1)) L q
  let G (p : Ω × (Fin n → UnitTorusCandidate)) := (mollifiedGaussianCoordinates φ W ε p.1,p.2)
  have hPres : MeasurePreserving G (physicalScreeningProductLaw P L q) ν₀ :=
    measurePreserving_physicalScreening_gaussianCoordinates φ W hε L q
  have hAe := ae_physicalGaussianScreening_terminalGap_of_supported_history hm hr hB counterterm L q Rμ hGap
  filter_upwards [hPres.quasiMeasurePreserving.ae hAe] with p hp
  have hOp : A₀.operator (G p) = A.operator p :=
    physicalGaussianScreening_operator_mollifiedGaussianCoordinates φ W q hm hB strength ε counterterm p
  change physicalScreeningGapAt m hm hr δ (A₀.operator (G p)) at hp
  rwa [hOp] at hp

/-- The literal spatially averaged mixed cumulant has the same constant-mode
response as the original white-noise test. -/
theorem integral_physicalRelativeMixedVZCumulant_eq_real_constantMoment_of_ae_gap
    [IsProbabilityMeasure P] {n : ℕ} {m r B strength ε δ t : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B) (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (counterterm L : ℝ) (q : Fin n → ScreeningRadius) (e : Fin 2 × Bool ≃ Fin 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hGap : let ξ := φ.sample W ε
      let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
      let A := physicalScreeningOnProduct m hm U q
      ∀ᵐ p ∂physicalScreeningProductLaw P L q, physicalScreeningGapAt m hm hr δ (A.operator p)) :
    let ξ := φ.sample W ε
    let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
    let A := physicalScreeningOnProduct m hm U q
    let ν := physicalScreeningProductLaw P L q
    let τ := r ^ 2
    let hτ := pow_pos hr 2
    let g := coupling strength ε
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    let z := W.evaluate (torusConstantNoiseTest 1)
    (∫ x, physicalRelativeCumulant ν ht V e x) =
      ((g * ∫ p, z p.1 * physicalTerminalConstantObservation m τ hm hτ A p ∂ν : ℝ) : ℂ) := by
  intro ξ U A ν τ hτ g V z
  let f := torusOperatorMode 1 (0 : Grid 4)
  have h := integral_physicalRelativeMixedVZCumulant_of_positive_gap ht φ W m τ hm hτ hB hε strength counterterm
    L q e (div_pos hδ hτ) hGap
  change (∫ x, physicalRelativeCumulant ν ht V e x) =
    (g : ℂ) * ∫ p, ⟪f, V 0 p f⟫_ℂ * (z p.1 : ℂ) ∂ν at h
  have hReal : (fun p ↦ ⟪f, V 0 p f⟫_ℂ * (z p.1 : ℂ)) =ᵐ[ν]
      fun p ↦ (↑(z p.1 * physicalTerminalConstantObservation m τ hm hτ A p) : ℂ) := by
    filter_upwards [hGap] with p hp
    have hUnit := screenedFactor_isUnit_of_positive_gap hm hτ (div_pos hδ hτ) (A.operator p) (A.operator_inner_symmetric p) hp
    have hSym : ⟪V 0 p f, f⟫_ℂ = ⟪f, V 0 p f⟫_ℂ :=
      effectivePotential_inner_symmetric hm hτ hUnit (A.operator_inner_symmetric p) f f
    have hConj : starRingEnd ℂ ⟪f, V 0 p f⟫_ℂ = ⟪f, V 0 p f⟫_ℂ :=
      (inner_conj_symm _ _).trans hSym
    have hImag : (⟪f, V 0 p f⟫_ℂ).im = 0 := by
      have hI := congrArg Complex.im hConj
      simp only [Complex.conj_im] at hI
      linarith
    have hC : ⟪f, V 0 p f⟫_ℂ = (↑(physicalTerminalConstantObservation m τ hm hτ A p) : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using hImag
    rw [hC, mul_comm, Complex.ofReal_mul]
  rw [h, integral_congr_ae hReal, integral_complex_ofReal, Complex.ofReal_mul]

/-- Normalize the genuine mixed cumulant by `g²` and compare it with the
marked response. Clipping and the physical rare-count mean are the only errors. -/
theorem abs_normalized_physicalMixedVZCovariance_sub_marked_le
    [IsProbabilityMeasure P] {n : ℕ} {m r B strength ε δ t : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hrm : r ^ 2 * m ≤ 1) (hB : 0 ≤ B) (hε : 0 < ε) (ht : 0 < t)
    (hg : coupling strength ε ≠ 0) (hδ : 0 < δ) (counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (e : Fin 2 × Bool ≃ Fin 4) (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (hδStages : ∀ i, 0 < (q i).delta)
    (hGap : ∀ (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ)),
      let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        physicalScreeningGapAt m hm hr δ ((A b).operator t)) :
    let ξ := φ.sample W ε
    let U := clampedScreeningInitial hB strength ε counterterm ξ (φ.measurable_sample W ε)
    let A := physicalScreeningOnProduct m hm U q
    let ν := physicalScreeningProductLaw P L q
    let τ := r ^ 2
    let hτ := pow_pos hr 2
    let g := coupling strength ε
    let K : ℝ≥0 := ⟨|g|, abs_nonneg _⟩
    let V := physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q
    |((∫ x, physicalRelativeCumulant ν ht V e x) / ((g : ℂ) ^ 2)).re -
      ∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν| ≤
      8 * (δ⁻¹) ^ 2 * P.real {ω | clampedPotential B strength ε (ξ ω) ≠ rawPotential strength ε (ξ ω)} +
      (2 * (2 * (2 * δ⁻¹ + 1) / τ)) * (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂ν).toReal / |g| := by
  intro ξ U A ν τ hτ g K V
  have hAe := ae_physicalWhiteNoiseTerminal_gap_of_supported_history hm hr hB hε counterterm L q φ W hGap
  have hMass := integral_physicalRelativeMixedVZCumulant_eq_real_constantMoment_of_ae_gap hm hr hB hε hδ ht
    counterterm L q e φ W hAe
  let z := W.evaluate (torusConstantNoiseTest 1)
  let M := ∫ p, z p.1 * physicalTerminalConstantObservation m τ hm hτ A p ∂ν
  let J := ∫ p, physicalTerminalConstantMarked m τ hm hτ A p ∂ν
  let C := (2 * (2 * (2 * δ⁻¹ + 1) / τ))
  let d := (∫⁻ p, physicalScreeningRareCountOnProduct m hm K U q p ∂ν).toReal
  let pClip := P.real {ω | clampedPotential B strength ε (ξ ω) ≠ rawPotential strength ε (ξ ω)}
  have h := abs_integral_physicalWhiteNoiseTerminalConstant_sub_marked_le hm hr hrm hB hε hg hδ
    counterterm L q φ W hδStages hGap
  change |M - g * J| ≤ (8 * (δ⁻¹) ^ 2 * |g|) * pClip + C * d at h
  change (∫ x, physicalRelativeCumulant ν ht V e x) = (((g * M) : ℝ) : ℂ) at hMass
  change |((∫ x, physicalRelativeCumulant ν ht V e x) / ((g : ℂ) ^ 2)).re - J| ≤
    8 * (δ⁻¹) ^ 2 * pClip + C * d / |g|
  rw [hMass, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  have hAlg : (g * M) / g ^ 2 - J = (M - g * J) / g := by
    field_simp [show g ≠ 0 from hg]
    ring
  rw [hAlg, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hg)).mpr
  refine h.trans_eq ?_
  field_simp [show |g| ≠ 0 from abs_ne_zero.mpr hg]
  ring

end
end FixedMass
