import Critical.LocalFailures
import Critical.SeedWork

/-! The half-height test and the original cutoff are priced at a
common threshold for the terminal sample and all preceding records. -/

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)

theorem half_both :
    ∀ᶠ B in atTop,
      (∀ u : ℝ, ∀ᶠ i in Cutoff.approach u,
        (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤
          Real.exp (-180*scale i.last)) ∧
      (∀ᶠ N in atTop, ∀ {L : ℝ} (p : Record.Point N L),
        (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) p.i) ≤
          Real.exp (-180*N)) := by
  obtain ⟨B₀,_,T,h⟩ := half_threshold W φ
  filter_upwards [eventually_ge_atTop B₀] with B hB
  constructor
  · intro u
    filter_upwards [Seed.limit (u := u) T] with i hi
    exact h B hB _ hi.1 i hi.2.1 hi.2.2.2
  · filter_upwards [eventually_ge_atTop T] with N hN L p
    exact h B hB N hN p.i p.size.length.symm.le p.size.strength

theorem ready {β L : ℝ} (hL : 0 ≤ L) :
    ∀ᶠ B in atTop, ∀ q : Plan β, ∃ T : ℝ, ∀ N ≥ T, ∀ i : Cutoff, N ≤ i.length →
      i.length ≤ 2*N → i.strength ≤ 2*Real.pi →
        Ready φ W q L B N i ∧
          (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤
            Real.exp (-180*N) := by
  obtain ⟨B₀,_,T,h⟩ := half_threshold W φ
  filter_upwards [eventually_ge_atTop B₀,Seed.ready (β := β) φ W hL] with B hB h' q
  obtain ⟨R,hR⟩ := h' q
  refine ⟨max R T,?_⟩
  intro N hN i hi hu hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  exact ⟨hR N h₁ i hi hu hs,h B hB N h₂ i hi hs⟩

end Critical.Shield.Method
