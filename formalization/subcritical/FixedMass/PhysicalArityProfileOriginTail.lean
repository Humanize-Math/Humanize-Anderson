import FixedMass.PhysicalArityProfileValidEnvelope
import FixedMass.PhysicalContinuationTails
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The origin tail in continuation controls the crude physical
arity profile by stationarity of the actual product law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileOriginTailUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalArityProfile_valid_clock_envelope_of_origin_tail
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength : ℝ} {M k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hc : 0 < c)
    (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) :
    ∃ C L₀ : ℝ, 1 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r₀ L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀) (s : ℝ),
      L₀ ≤ L → ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      let r := Real.exp s*r₀
      let hr := mul_pos (Real.exp_pos s) hr₀
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Uv := physicalScreeningValidOnProduct hm U q
      let V := ordinaryEffectivePath hm r₀ Uv.operator s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let z := roughThreshold strength L k₀
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      (∀ p, physicalScreeningGapAt m hm hr δ (Uv.operator p)) →
      physicalOrdinaryRoughTail P L m hm hr₀ hα U q s z ≤ Real.exp (-(c*L*z^2)) →
      ∀ k, 1 ≤ k → k ≤ M →
      physicalArityProfile μ ht V r 8 k ≤
        ENNReal.ofReal (((C*(1+Real.log L)^(k₀+12))*(strength*L^(-1/2 : ℝ)))^k) := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalArityProfile_valid_clock_envelope
    (P := P) (M := M) hm hδ hα hA hc hstrength hk₀
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r₀ L hBclamp hε hr₀ s hL counterterm q r hr μ U Uv V ht z hR hπ hTime hReach hGap hTail
  let R := physicalScreeningOnProduct m hm U q
  let A (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential
    (cutoffGreen m (r^2) hm (pow_pos hr 2)) (R.operator p)
  let hT := mul_pos hα (sq_pos_of_pos hr)
  have hEq : ordinaryEffectivePath hm r₀ R.operator s = A :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hr R.operator s rfl
  have hRough : physicalOrdinaryRoughTail P L m hm hr₀ hα U q s z =
      μ.real (physicalRoughKernelGood hT r z A 0)ᶜ := by
    unfold physicalOrdinaryRoughTail
    change μ.real (physicalRoughKernelGood _ (r₀*Real.exp s) z
      (ordinaryEffectivePath hm r₀ R.operator s) 0)ᶜ = _
    rw [hEq]
    have hRad : r₀*Real.exp s = r := mul_comm _ _
    have hGood {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a=b) :
        physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos ha)) a z A 0 =
          physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos hb)) b z A 0 := by
      subst b
      rfl
    rw [hGood (mul_pos hr₀ (Real.exp_pos s)) hr hRad]
  refine h φ W hBclamp hε hr₀ s hL counterterm q hR hπ hTime hReach hGap ?_
  intro x
  change μ (physicalRoughKernelGood hT r z (ordinaryEffectivePath hm r₀ R.operator s) x)ᶜ ≤ _
  rw [hEq]
  have hS : μ (physicalRoughKernelGood hT r z A x)ᶜ = μ (physicalRoughKernelGood hT r z A 0)ᶜ :=
    measure_physicalRoughKernelGood_eq_origin P φ W m (r^2) hm (pow_pos hr 2)
      hBclamp hε hT hr strength counterterm L q x
  rw [hS,← ofReal_measureReal (μ := μ),← hRough]
  exact ENNReal.ofReal_le_ofReal hTail

end FixedMass
