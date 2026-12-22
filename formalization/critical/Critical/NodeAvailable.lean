import Critical.SamplingRecord
import Critical.NodeThreshold

/-! Uniformity at all recorded points; the insertion plan and the
clipping constant are chosen before the test sequence. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 180000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {c B L : ℝ} (d : LocalPlan c) (q : Plan d.s.β) (m : Method q.setup)
  {j : ℕ} (p : Record.Point (scale j) L)



structure Available (B : ℝ) : Prop where
  basis : m.ReadyBasis φ (L+1) B
  range : m.NodeRange W φ d q (L+1) B j p.i
  layers : Seed.Ready φ (Seed.copy W 0) q L B (scale j) p.i
  aux : RecordValid d q p → RecordAux W φ d q m p B
  separated : d.s.r j = Real.exp (-d.s.b*scale j)

theorem available (hl : 0 ≤ L) (hp : 63 ≤ d.power) :
    ∀ᶠ B in atTop, ∀ (q : Plan d.s.β) (m : Method q.setup), m.ReadyBasis φ (L+1) B →
    ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) L, Available W φ d q m p B := by
  filter_upwards [ranges W φ,early_averages W φ,Seed.ready (β := d.s.β) φ (Seed.copy W 0) hl]
    with B h₁ h₂ h₃
  intro q m basis
  obtain ⟨T,ht⟩ := h₃ q
  have hh := add_nonneg hl zero_le_one
  filter_upwards [h₁ d q m hh hp basis,scale_tendsto.eventually (h₂ m hh basis),
    scale_tendsto.eventually (eventually_ge_atTop T),d.separated] with j hr ha hT hs
  intro p
  have lo : scale j ≤ p.i.length := p.size.length.ge
  have hi : p.i.length ≤ 2*scale j := by linarith only [p.size.length,scale_pos j]
  have hc : Record.Corridor p.i.length p.i := by rw [p.size.length]; exact p.size
  exact ⟨basis,hr p.i lo hi hc,ht _ hT p.i lo hi hc.strength,
    fun hv => ha p.i lo hi hc p.c _ (point_mass p.size.length p.mass)
      (principal_of_valid d q p hv),hs⟩

end Critical.Shield.Method
