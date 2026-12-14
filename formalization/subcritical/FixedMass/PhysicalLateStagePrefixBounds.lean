import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalNonlinearSameSample
import FixedMass.PhysicalContinuationTails
import FixedMass.PhysicalJumpLocalException

/-! The gap bounds on valid prefix representatives transfer to the
original finite product at once for every time in each interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

theorem ae_physicalScreeningOnSchedulePrefix_gapOn_of_valid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ : ℝ} (hm : 0 < m) (L : ℝ) (U : ScreeningPotentialSection Ω)
    {N j : ℕ} (q : Fin N → ScreeningRadius) (hj : j ≤ N)
    (r : ℝ → ℝ) (hr : ∀ t, 0 < r t) (I : Set ℝ)
    (hValid : ∀ p t, t ∈ I → physicalScreeningGapAt m hm (hr t) δ
      ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hj)).operator p)) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, ∀ t ∈ I, physicalScreeningGapAt m hm (hr t) δ
      ((physicalScreeningOnSchedulePrefix m hm U q hj).operator p) := by
  let view := screeningPrefixView (Ω := Ω) hj
  have hView := measurePreserving_screeningPrefixView P L hj q
  have hAE : ∀ᵐ p ∂physicalScreeningProductLaw P L q, validScreeningSample (view p) = id (view p) :=
    hView.quasiMeasurePreserving.ae (ae_validScreeningSample_eq P L (q ∘ Fin.castLE hj))
  filter_upwards [hAE] with p hp
  intro t ht
  rw [physicalScreeningOnSchedulePrefix_operator]
  change physicalScreeningGapAt m hm (hr t) δ
    ((physicalScreeningOnProduct m hm U (q ∘ Fin.castLE hj)).operator (view p))
  have h := hValid (view p) t ht
  rw [physicalScreeningValidOnProduct_operator,hp] at h
  exact h

theorem ae_physicalScreeningOnProduct_gap_of_valid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ r : ℝ} (hm : 0 < m) (hr : 0 < r) (L : ℝ) (U : ScreeningPotentialSection Ω)
    {N : ℕ} (q : Fin N → ScreeningRadius)
    (hValid : ∀ p, physicalScreeningGapAt m hm hr δ ((physicalScreeningValidOnProduct hm U q).operator p)) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q, physicalScreeningGapAt m hm hr δ
      ((physicalScreeningOnProduct m hm U q).operator p) := by
  filter_upwards [ae_validScreeningSample_eq P L q] with p hp
  have h := hValid p
  rw [physicalScreeningValidOnProduct_operator,hp] at h
  exact h

theorem ae_physicalScreeningPrefixSection_gap_of_valid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ r : ℝ} (hm : 0 < m) (hr : 0 < r) (L : ℝ) (U : ScreeningPotentialSection Ω)
    {N : ℕ} (q : Fin (N+1) → ScreeningRadius)
    (hValid : ∀ p, physicalScreeningGapAt m hm hr δ
      ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castSucc)).operator p)) :
    ∀ᵐ p ∂physicalScreeningProductLaw P L q,
      physicalScreeningGapAt m hm hr δ ((physicalScreeningPrefixSection m hm U q).operator p) := by
  have h := ae_physicalScreeningOnProduct_gap_of_valid (P := P) hm hr L U (q ∘ Fin.castSucc) hValid
  have hView := measurePreserving_screeningLastPrefixView P L q
  filter_upwards [hView.quasiMeasurePreserving.ae h] with p hp
  rw [physicalScreeningPrefixSection,ScreeningPotentialSection.operator_reindex]
  exact hp

set_option maxHeartbeats 1300000 in
theorem measure_physicalRoughKernelBad_onSchedulePrefix_eq_origin
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {N j : ℕ} (q : Fin N → ScreeningRadius) (hj : j ≤ N)
    (v z : ℝ) (x : UnitTorus) :
    let r := r₀*Real.exp v
    let hr := mul_pos hr₀ (Real.exp_pos v)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let V := ordinaryEffectivePath hm r₀ (physicalScreeningOnSchedulePrefix m hm U q hj).operator v
    μ (physicalRoughKernelGood ht r z V x)ᶜ =
      ENNReal.ofReal (physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj) v z) := by
  intro r hr ht U μ V
  let q₀ := q ∘ Fin.castLE hj
  let view := screeningPrefixView (Ω := Ω) hj
  let ν := physicalScreeningProductLaw P L q₀
  let U₀ := physicalScreeningOnProduct m hm U q₀
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let V₀ := effectivePotential K ∘ U₀.operator
  have hView := measurePreserving_screeningPrefixView P L hj q
  have hM (f : UnitTorusL2) : Measurable (fun p ↦ V₀ p f) :=
    (U₀.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
  have hEq : V = V₀ ∘ view := by
    funext p
    change ordinaryEffectivePath hm r₀ (physicalScreeningOnSchedulePrefix m hm U q hj).operator v p = _
    rw [ordinaryEffectivePath_eq_at_logRadius hm hr₀]
    change effectivePotential K ((physicalScreeningOnSchedulePrefix m hm U q hj).operator p) = _
    rw [physicalScreeningOnSchedulePrefix_operator]
    rfl
  have hSet : (physicalRoughKernelGood ht r z V x)ᶜ = view ⁻¹' (physicalRoughKernelGood ht r z V₀ x)ᶜ := by
    ext p
    rw [hEq]
    rfl
  have hOrigin := measure_physicalRoughKernelGood_eq_origin P φ W m (r^2) hm (pow_pos hr 2)
    hB hε ht hr strength C L q₀ x (z := z)
  rw [hSet,hView.measure_preimage (measurableSet_physicalRoughKernelGood ht hr V₀ hM x).compl.nullMeasurableSet]
  exact hOrigin.trans (by rw [physicalOrdinaryRoughTail_eq_at_cutoff,ofReal_measureReal])

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryLastJump_probabilistic_bounds_of_valid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ ε B : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hε : 0 < ε) (strength C L : ℝ)
    {n : ℕ} (q : Fin (n+1) → ScreeningRadius) (a : ℝ≥0∞) :
    let Q := q (Fin.last n)
    let q₀ := q ∘ Fin.castSucc
    let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let V := physicalScreeningOnProduct m hm U q₀
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L q₀
    (ν {p | screeningEnergy m hm Q V p 0 < 5*Q.delta} ≤ a) →
    (∀ p, physicalScreeningGapAt m hm Q.radius_pos δ
      ((physicalScreeningValidOnProduct hm U q₀).operator p)) →
    (∀ p, physicalScreeningGapAt m hm Q.radius_pos δ
      ((physicalScreeningValidOnProduct hm U q).operator p)) →
    (∀ x, ν {p | screeningEnergy m hm Q V p x < 5*Q.delta} ≤ a) ∧
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm Q.radius_pos δ ((physicalScreeningPrefixSection m hm U q).operator p)) ∧
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm Q.radius_pos δ ((physicalScreeningOnProduct m hm U q).operator p)) := by
  intro Q q₀ U V μ ν hRare hPre hPost
  refine ⟨?_,ae_physicalScreeningPrefixSection_gap_of_valid hm Q.radius_pos L U q hPre,
    ae_physicalScreeningOnProduct_gap_of_valid hm Q.radius_pos L U q hPost⟩
  intro x
  exact (measure_physicalScreeningEnergy_lt_eq φ W m hm hB hε strength C L q₀ Q x 0 (5*Q.delta)).le.trans hRare

set_option maxHeartbeats 1300000 in
theorem measure_physicalRoughKernelBad_eq_origin_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hB : 0 ≤ B) (hε : 0 < ε)
    (strength C L : ℝ) {j : ℕ} (q : Fin j → ScreeningRadius) (v z : ℝ) (x : UnitTorus) :
    let r := r₀*Real.exp v
    let hr := mul_pos hr₀ (Real.exp_pos v)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let U := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let μ := physicalScreeningProductLaw P L q
    let V := ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator v
    μ (physicalRoughKernelGood ht r z V x)ᶜ = ENNReal.ofReal (physicalOrdinaryRoughTail P L m hm hr₀ hα U q v z) := by
  intro r hr ht U μ V
  let V₀ (p : Ω × (Fin j → UnitTorusCandidate)) := effectivePotential
    (cutoffGreen m (r^2) hm (pow_pos hr 2)) ((physicalScreeningOnProduct m hm U q).operator p)
  have hEq : V = V₀ := ordinaryEffectivePath_eq_at_logRadius hm hr₀ _ _
  have hOrigin := measure_physicalRoughKernelGood_eq_origin P φ W m (r^2) hm (pow_pos hr 2)
    hB hε ht hr strength C L q x (z := z)
  rw [hEq]
  exact hOrigin.trans (by rw [physicalOrdinaryRoughTail_eq_at_cutoff,ofReal_measureReal])

end FixedMass
