import FixedMass.PhysicalMarkedMixedGeneratorSymmetry
import FixedMass.PhysicalMarkedMeanStationarity

/-! Stationarity of arbitrary marked slots and their means on the
valid representative of the physical prefix law. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarkedValid_slots_translate {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {m τ t ε B : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (choice : I → Bool) (a : UnitTorus) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningValidOnProduct hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreen m τ hm hτ
    let F (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := markedEffectiveChoice K (U.operator ω) (choice i)
    physicalHeatCumulant μ ht F ((a+·) ∘ x) = physicalHeatCumulant μ ht F x := by
  intro μ U K F
  let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
  let U' := physicalScreeningOnProduct m hm U₀ q
  let G (i : I) (ω : Ω × (Fin n → UnitTorusCandidate)) := markedEffectiveChoice K (U'.operator ω) (choice i)
  have hF : F = fun i => G i ∘ validScreeningSample := by
    funext i ω
    exact congrArg (fun A => markedEffectiveChoice K A (choice i)) (physicalScreeningValidOnProduct_operator hm U₀ q ω)
  rw [hF,physicalHeatCumulant_comp_validScreeningSample P L q ht G]
  exact physicalEffectiveCumulant_translate ht φ W m τ hm hτ hB hε strength C L q choice x a

set_option maxHeartbeats 1300000 in
theorem physicalMarkedValid_mean_translate {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m τ t ε B : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (ht : 0 < t) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (mark : Bool) (a : UnitTorus) (z : UnitTorus × UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningValidOnProduct hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreen m τ hm hτ
    let F (ω : Ω × (Fin n → UnitTorusCandidate)) := markedEffectiveChoice K (U.operator ω) mark
    (∫ ω,physicalHeatSmoothedKernel ht (F ω) (a+z.1,a+z.2) ∂μ) =
      ∫ ω,physicalHeatSmoothedKernel ht (F ω) z ∂μ := by
  intro μ U K F
  let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
  let U' := physicalScreeningOnProduct m hm U₀ q
  let G (ω : Ω × (Fin n → UnitTorusCandidate)) := markedEffectiveChoice K (U'.operator ω) mark
  have hF : F =ᵐ[μ] G := (ae_validScreeningSample_eq P L q).mono fun ω hω => by
    change markedEffectiveChoice K (U.operator ω) mark = G ω
    rw [physicalScreeningValidOnProduct_operator,hω,id_eq]
  have h (z : UnitTorus × UnitTorus) :
      (∫ ω,physicalHeatSmoothedKernel ht (F ω) z ∂μ) =
        ∫ ω,physicalHeatSmoothedKernel ht (G ω) z ∂μ :=
    integral_congr_ae (hF.mono fun ω hω => congrArg (fun A => physicalHeatSmoothedKernel ht A z) hω)
  rw [h,h]
  exact physicalEffectiveHeatKernel_mean_translate ht φ W m τ hm hτ hB hε strength C L q mark a z

set_option maxHeartbeats 1300000 in
theorem physicalMarkedValid_clockInsertion_translate {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {m r₀ t ε B : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    (s : ℝ) (choice : I → Bool) (left right : Bool) (i : I) (a : UnitTorus) (x : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningValidOnProduct hm
      (clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)) q
    let K := cutoffGreenLog m hm r₀ s
    let H := cutoffHeatLog m hr s
    let F := physicalMixedMarkedGeneratorSlots K H U.operator choice left right i
    physicalHeatCumulant μ ht F ((a+·) ∘ x) = physicalHeatCumulant μ ht F x := by
  intro μ U K H F
  have hτ := cutoffTime_pos hr s
  have hK : K = cutoffGreen m (cutoffTime r₀ s) hm hτ := cutoffGreenPath_of_pos hm hτ
  let F' := physicalMixedMarkedGeneratorSlots (cutoffGreen m (cutoffTime r₀ s) hm hτ) H U.operator choice left right i
  have hF : F = F' := congrArg (fun A => physicalMixedMarkedGeneratorSlots A H U.operator choice left right i) hK
  rw [hF]
  exact physicalMixedMarkedGeneratorSlots_valid_translate hm hτ ht hε hB φ W strength C L q a H
    (torusTranslateOperator_cutoffHeatLog a hr s) choice left right i x

end FixedMass
