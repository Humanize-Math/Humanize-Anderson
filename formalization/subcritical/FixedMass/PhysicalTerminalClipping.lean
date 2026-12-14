import FixedMass.PhysicalTruncation
import FixedMass.PhysicalTerminalRough

/-! The actual terminal response uses the real measure of the original
clipping event. This is the same Gaussian truncation tail. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalClipping_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem UnitTorusMollifier.exists_real_truncation_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {strength A : ℝ} (hstrength : 0 < strength) (hA : 0 < A) :
    ∃ B₀ > 0, ∀ᶠ ε in cutoffFilter, ∀ B ≥ B₀,
      P.real {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠
        rawPotential strength ε (φ.sample W ε ω)} ≤ Real.exp (-A * logCutoff ε) := by
  obtain ⟨B₀,hB₀,hTail⟩ := φ.truncation_error W hstrength hA
  refine ⟨B₀,hB₀,hTail.mono fun ε hε B hB ↦ ?_⟩
  have hSub : {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠
      rawPotential strength ε (φ.sample W ε ω)} ⊆
      {ω | clampedPotential B₀ strength ε (φ.sample W ε ω) ≠ rawPotential strength ε (φ.sample W ε ω)} := by
    intro ω h
    contrapose! h
    simp only [mem_setOf_eq,not_not] at h ⊢
    have h₀ := (clampedPotential_eq_iff hB₀.le (φ.sample W ε ω)).1 h
    exact (clampedPotential_eq_iff (hB₀.le.trans hB) (φ.sample W ε ω)).2
      (fun z ↦ (h₀ z).trans (div_le_div_of_nonneg_right hB (sq_nonneg _)))
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono hSub).trans hε)

end FixedMass
