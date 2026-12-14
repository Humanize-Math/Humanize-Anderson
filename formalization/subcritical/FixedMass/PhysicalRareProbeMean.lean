import FixedMass.PhysicalRareTensorPrefixMean
import FixedMass.PhysicalRareTensorMeanFromHistory
import FixedMass.RarePhysicalTensorNormalization
import FixedMass.PhysicalLateStagePrefixBounds

/-! The mean of a normalized rare probe on the full schedule tends to
zero through the actual zeroth mode and projected first-cumulant band. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem singlePhysicalTensor_congr_heat_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s = t) (f k : C(UnitTorus, ℝ)) (V : UnitTorusOperator) :
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ s) (fun _ ↦ s) (fun _ ↦ hs) (fun _ ↦ hs) V =
    physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f) (fun _ ↦ k)
      (fun _ ↦ t) (fun _ ↦ t) (fun _ ↦ ht) (fun _ ↦ ht) V := by
  subst t
  rfl

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3500 in
theorem exists_abs_physicalRareProbeMean_of_true_prefix_bands
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp R A₀ D : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBc : 0 ≤ Bclamp)
      (hR : 0 < R) [Fact (0 < (1:ℝ)/R)]
      (strength counterterm L stop : ℝ) {n ℓ : ℕ} (hℓ : ℓ ≤ n) (q : Fin n → ScreeningRadius)
      {f k : C(Coordinates 4, ℝ)}
      (hfc : HasCompactSupport (f : Coordinates 4 → ℝ)) (hkc : HasCompactSupport (k : Coordinates 4 → ℝ))
      (hFs : tsupport (f : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R))
      (hKs : tsupport (k : Coordinates 4 → ℝ) ⊆ rareCenteredOpenCell (1/R)),
    let b := Real.exp stop*r₀
    let hb := mul_pos (Real.exp_pos stop) hr₀
    let hθ := mul_pos hα (sq_pos_of_pos hb)
    let μ := physicalScreeningProductLaw P L q
    let q₀ := q ∘ Fin.castLE hℓ
    let ν := physicalScreeningProductLaw P L q₀
    let init := clampedScreeningInitial hBc strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init q₀
    let Vfull := physicalScreeningOnSchedulePrefix m hm init q hℓ
    let G := cutoffGreen m (b^2) hm (pow_pos hb 2)
    let V := effectivePotential G ∘ U.operator
    let F := physicalRelativeCumulant ν hθ (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
    let A := rareWeightedProbeNorm f*rareWeightedProbeNorm k
    let f₀ := rarePhysicalOuterTest (1/R) f.continuous hfc hFs
    let k₀ := rarePhysicalOuterTest (1/R) k.continuous hkc hKs
    let Ψ := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ A⁻¹) (fun _ ↦ f₀) (fun _ ↦ k₀)
      (fun _ ↦ α*cutoffTime r₀ stop) (fun _ ↦ α*cutoffTime r₀ stop)
      (fun _ ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le)
      (fun _ ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le)
    0 < A → (∀ p, physicalScreeningGapAt m hm hb δ (U.operator p)) →
    |physicalNormalizedMean P L m hm r₀ hBc strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      q₀ (unitTorusConstantDomain : UnitTorusL2) (counterterm,stop)| ≤ A₀ →
    ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*b^2) F) ≤ D →
    |∫ p, Ψ (ordinaryEffectivePath hm r₀ Vfull.operator stop p) ∂μ| ≤ C*(R/b)^2*(K*A₀+D) := by
  obtain ⟨C,K,hC,hK,hMean⟩ := exists_abs_physicalRareTensor_mean_of_true_ordinary_bands hm hδ hα
  refine ⟨C,K,hC,hK,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp R A₀ D hr₀ hε hBc hR _ strength counterterm L stop n ℓ hℓ q f k hfc hkc hFs hKs
    b hb hθ μ q₀ ν init U Vfull G V F A f₀ k₀ Ψ hA hGap hMean₀ hProj
  let af := rareWeightedProbeNorm f
  let ak := rareWeightedProbeNorm k
  have hf (x : UnitTorus) : ‖f₀ x‖ ≤ (af/R)*coarsePolynomialWeight R x := by
    have h := rarePhysicalOuterTest_weighted_bound (1/R) f.continuous hfc hFs (le_rareWeightedProbeNorm f hfc) x
    simpa only [Real.norm_eq_abs,one_div,inv_inv,f₀,af] using h
  have hk (x : UnitTorus) : ‖k₀ x‖ ≤ (ak/R)*coarsePolynomialWeight R x := by
    have h := rarePhysicalOuterTest_weighted_bound (1/R) k.continuous hkc hKs (le_rareWeightedProbeNorm k hkc) x
    simpa only [Real.norm_eq_abs,one_div,inv_inv,k₀,ak] using h
  let V₀ := physicalScreeningOnProduct m hm init q₀
  let W₀ (p : Ω × (Fin ℓ → UnitTorusCandidate)) := effectivePotential G (V₀.operator p)
  have hGap₀ : ∀ᵐ p ∂ν, physicalScreeningGapAt m hm hb δ (V₀.operator p) :=
    ae_physicalScreeningOnProduct_gap_of_valid hm hb L init q₀ hGap
  have hCut : cutoffTime r₀ stop = b^2 := cutoffTime_eq_clockRadius_sq r₀ stop
  have hY : ordinaryEffectivePath hm r₀ Vfull.operator stop =
      effectivePotential G ∘ Vfull.operator :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hb Vfull.operator stop rfl
  have hI : (∫ p, Ψ (ordinaryEffectivePath hm r₀ Vfull.operator stop p) ∂μ) =
      ∫ p, Ψ (W₀ p) ∂ν := by
    rw [hY]
    exact integral_physicalMixedHeatTensor_of_screening_prefix hℓ hm hb hδ init q L
      (fun _ : Unit ↦ A⁻¹) (fun _ ↦ f₀) (fun _ ↦ k₀) (fun _ ↦ α*cutoffTime r₀ stop)
      (fun _ ↦ α*cutoffTime r₀ stop) (fun _ ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le)
      (fun _ ↦ (mul_pos hα (cutoffTime_pos hr₀ _)).le) hGap₀
  let T := physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f₀) (fun _ ↦ k₀)
    (fun _ ↦ α*b^2) (fun _ ↦ α*b^2) (fun _ ↦ hθ.le) (fun _ ↦ hθ.le)
  have hEqual (p : Ω × (Fin ℓ → UnitTorusCandidate)) : Ψ (W₀ p) = A⁻¹*T (W₀ p) := by
    have h := physicalMixedHeatTensorFunctional_single_smul (A⁻¹)
      (mul_pos hα (cutoffTime_pos hr₀ stop)).le (mul_pos hα (cutoffTime_pos hr₀ stop)).le f₀ k₀ (W₀ p)
    have hT : T (W₀ p) = physicalMixedHeatTensorFunctional (fun _ : Unit ↦ 1) (fun _ ↦ f₀) (fun _ ↦ k₀)
        (fun _ ↦ α*cutoffTime r₀ stop) (fun _ ↦ α*cutoffTime r₀ stop)
        (fun _ ↦ (mul_pos hα (cutoffTime_pos hr₀ stop)).le)
        (fun _ ↦ (mul_pos hα (cutoffTime_pos hr₀ stop)).le) (W₀ p) := by
      exact singlePhysicalTensor_congr_heat_time hθ.le (mul_pos hα (cutoffTime_pos hr₀ stop)).le
        (congrArg (α*·) hCut.symm) f₀ k₀ (W₀ p)
    rw [hT]
    exact h
  have hBound : |∫ p,T (W₀ p) ∂ν| ≤ C*af*ak*(R/b)^2*(K*A₀+D) :=
    hMean φ W hr₀ hε hBc hR (rareWeightedProbeNorm_nonneg f hfc) (rareWeightedProbeNorm_nonneg k hkc)
      strength counterterm L stop q₀ f₀ k₀ hf hk hGap hMean₀ hProj
  rw [hI,show (∫ p,Ψ (W₀ p) ∂ν) = ∫ p,A⁻¹*T (W₀ p) ∂ν from integral_congr_ae (.of_forall hEqual),
    integral_const_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hA.le)]
  refine (mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hA.le)).trans_eq ?_
  have hAf : af*ak=A := rfl
  rw [show C*af*ak = C*A from (mul_assoc C af ak).trans (congrArg (C*·) hAf)]
  field_simp [hA.ne']
  <;> ring

end FixedMass
