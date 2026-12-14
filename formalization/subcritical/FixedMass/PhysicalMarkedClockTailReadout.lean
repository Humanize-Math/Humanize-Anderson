import FixedMass.PhysicalContinuationTails
import FixedMass.ScreeningEnergyLaw
import FixedMass.PhysicalMarkedScheduleThreshold

/-! Readouts from the actual ordinary continuation probabilities used by
the marked moment estimates, centered at any location. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance physicalMarkedClockTailReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalMarkedClock_roughTail_at_center_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α ε B : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (s z : ℝ) (x : UnitTorus) (A : ℝ) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningOnProduct m hm U₀ q
    let r := r₀*Real.exp s
    let hr := mul_pos hr₀ (Real.exp_pos s)
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let V := ordinaryEffectivePath hm r₀ U.operator s
    physicalOrdinaryRoughTail P L m hm hr₀ hα U₀ q s z ≤ A →
    μ (physicalRoughKernelGood ht r z V x)ᶜ ≤ ENNReal.ofReal A := by
  intro μ U₀ U r hr ht V hTail
  have hV : V = effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) ∘ U.operator :=
    ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
  have hM : μ (physicalRoughKernelGood ht r z V x)ᶜ = μ (physicalRoughKernelGood ht r z V 0)ᶜ := by
    rw [hV]
    exact measure_physicalRoughKernelGood_eq_origin P φ W m (r^2) hm (pow_pos hr 2) hB hε ht hr
      strength C L q x
  rw [hM,← ofReal_measureReal (μ := μ)]
  exact ENNReal.ofReal_le_ofReal hTail

theorem physicalMarkedClock_activation_at_center_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m ε B : ℝ} (hm : 0 < m) (hε : 0 < ε) (hB : 0 ≤ B)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (S : ScreeningRadius) (x : UnitTorus) (A : ℝ≥0∞) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningOnProduct m hm U₀ q
    μ {ω | screeningEnergy m hm S U ω 0 < 5*S.delta} ≤ A →
    μ {ω | screeningEnergy m hm S U ω x < 5*S.delta} ≤ A := by
  intro μ U₀ U hTail
  rw [measure_physicalScreeningEnergy_lt_eq φ W m hm hB hε strength C L q S x 0 (5*S.delta)]
  exact hTail

end FixedMass
