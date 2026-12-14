import FixedMass.PhysicalProjectedNormMeasurability
import FixedMass.ScreeningClockMeasurable

/-! Measurability of the projected norm read at the reached physical
screening prefix at each observation clock time. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalProjectedClockMeasurabilityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1900000 in
theorem measurable_physicalProjectedClockNorm {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m r₀ α δ ε B S : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : 0 < α) (hδ : 0 < δ)
    (hε : 0 < ε) (hB : 0 ≤ B) (strength counterterm L : ℝ)
    (n : ℕ) (Q : (j : ℕ) → Fin j → ScreeningRadius) (t : ℕ → ℝ)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    let μ (j : ℕ) := physicalScreeningProductLaw P L (Q j)
    let U₀ := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U (j : ℕ) := physicalScreeningValidOnProduct hm U₀ (Q j)
    let r (s : ℝ) := Real.exp s*r₀
    let V (j : ℕ) := ordinaryEffectivePath hm r₀ (U j).operator
    let b (j : ℕ) := if j=n then S else t (j+1)
    let N (j : ℕ) (s : ℝ) := ordinaryCumulantNorm k (r s) (removeCumulantDiagonal (α*cutoffTime r₀ s)
      (physicalRelativeCumulant (μ j) (mul_pos hα (cutoffTime_pos hr₀ s)) (fun _ : Fin k ↦ V j s) e))
    (∀ j ≤ n, (r (b j))^2 ≤ (1+δ/2)*(r (t j))^2) →
    (∀ j ≤ n, ∀ ω, physicalScreeningGapAt m hm (mul_pos (Real.exp_pos (t j)) hr₀) (3*δ) ((U j).operator ω)) →
    Measurable (fun s : Icc (t 0) S ↦ N (screeningClockPrefixIndex t n s.1) s.1) := by
  intro μ U₀ U r V b N hRatio hPost
  apply measurable_screeningClockCurve t n S N
  intro j hj
  let Uj := physicalScreeningOnProduct m hm U₀ (Q j)
  let Vj := ordinaryEffectivePath hm r₀ Uj.operator
  have hM := measurable_physicalProjectedNorm_validInterval φ W hm hr₀ hα hδ hε hB
    strength counterterm L (Q j) k e (hRatio j hj) (hPost j hj)
  have hEq (s : Icc (t j) (b j)) :
      N j s.1 = ordinaryCumulantNorm k (r s.1) (removeCumulantDiagonal (α*cutoffTime r₀ s.1)
        (physicalRelativeCumulant (μ j) (mul_pos hα (cutoffTime_pos hr₀ s.1)) (fun _ : Fin k ↦ Vj s.1) e)) := by
    dsimp only [N,μ,V,U,Vj,Uj]
    rw [physicalRelativeCumulant_validEffectivePath (r₀ := r₀) P L (Q j) hm
      (mul_pos hα (cutoffTime_pos hr₀ s.1)) U₀ s.1 e]
  rw [funext hEq]
  exact hM

end FixedMass
