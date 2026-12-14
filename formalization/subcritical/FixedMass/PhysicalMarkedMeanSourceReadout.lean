import FixedMass.PhysicalMarkedClockArityReadout
import FixedMass.PhysicalCumulantAnchoredNorm

/-! The projected marked mean source is controlled by the normalized
ordinary one-slot arity and the actual mixed covariance in both orders. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedMeanSourceReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2100000 in
theorem physicalOrdinaryMeanClock_norm_le_of_arity {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t δ ε B : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ q
    let r := r₀*Real.exp s
    let hr := mul_pos hr₀ (Real.exp_pos s)
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let F (z : UnitTorus × UnitTorus) := ∫ ω,physicalHeatSmoothedKernel ht (V ω) z ∂μ
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    physicalArityProfile μ ht V r 8 1 ≤ ENNReal.ofReal M →
    ordinaryCumulantNorm 1 r (meanRelativeKernel F) ≤ M := by
  intro μ U₀ U r hr V F hGap hProfile
  obtain ⟨D,hD,hI,hV,_,hVm,_⟩ := U.exists_clockEffectiveFields_bounds hm hr₀ hδ s hGap
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (r^2) hm (pow_pos hr 2) :=
    cutoffGreenLog_eq_of_radius hm hr₀ hr rfl
  have hS (y : UnitTorus) (x : Fin 1 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : Fin 1 => V) ((y+·) ∘ x) = physicalHeatCumulant μ ht (fun _ : Fin 1 => V) x := by
    have h := physicalMarkedValid_slots_translate hm (pow_pos hr 2) ht hε hB φ W strength C L q
      (fun _ : Fin 1 => false) y x
    have hEq : V = effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator :=
      ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
    simpa only [hEq,Function.comp_apply,markedEffectiveChoice,Bool.false_eq_true,if_false] using h
  let e := physicalMeanEndpointOrder
  let A (_ : Fin 1) := V
  let G := physicalRelativeCumulant μ ht A e
  have hG : G = meanRelativeKernel F := by
    funext z
    exact physicalRelativeCumulant_mean_eq_expectedHeatKernel μ ht V z
  have hInt := integrable_weighted_physicalRelativeCumulant_of_operator_bound μ ht hr hD A
    (fun _ => hVm) (fun _ => hV) e
  have hQ : physicalArityProfile μ ht V r 8 1 = ENNReal.ofReal (ordinaryCumulantNorm 1 r G) :=
    physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ ht hr 1 A e (fun _ => hVm) hS hInt
  rw [← hG]
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rwa [← hQ]

set_option maxHeartbeats 1550000 in
theorem physicalMarkedMeanClock_source_le_of_arities {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t δ ε B : ℝ}
    (hm : 0 < m) (hr₀ : 0 < r₀) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s : ℝ) {M Q J₀ : ℝ}
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hJ₀ : 0 ≤ J₀) :
    let μ := physicalScreeningProductLaw P L q
    let init := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init q
    let r := r₀*Real.exp s
    let hr := mul_pos hr₀ (Real.exp_pos s)
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J := effectiveMarked (cutoffGreenLog m hm r₀ s) ∘ U.operator
    let F (A : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
      ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂μ
    let Pair (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
      physicalRelativeCumulant μ ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
    (∀ ω, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
    physicalMarkedArityProfile μ ht V J r 8 2 ≤ ENNReal.ofReal M → physicalArityProfile μ ht V r 8 1 ≤ ENNReal.ofReal Q →
    scaledCumulantNorm 0 r (meanRelativeKernel (F J)) ≤ J₀ →
    scaledCumulantNorm (-2) r (Pair J V)+scaledCumulantNorm (-2) r (Pair V J)+
      2*scaledCumulantNorm 0 r (meanRelativeKernel (F J))*ordinaryCumulantNorm 1 r (meanRelativeKernel (F V)) ≤
        2*M+2*J₀*Q := by
  intro μ init U r hr V J F Pair hGap hMarked hOrd hJ
  obtain ⟨_,hJV,hVJ⟩ := physicalMarkedClock_covariances_le_of_arity hm hr₀ ht hδ hε hB φ W strength C L q s
    hM hGap hMarked
  have hMean := physicalOrdinaryMeanClock_norm_le_of_arity hm hr₀ ht hδ hε hB φ W strength C L q s hQ hGap hOrd
  calc
    _ ≤ (M+M)+2*J₀*Q := add_le_add (add_le_add hJV hVJ) (mul_le_mul
      (mul_le_mul_of_nonneg_left hJ (by norm_num)) hMean (scaledCumulantNorm_nonneg hr _ _) (by positivity))
    _ = _ := by ring

end FixedMass
