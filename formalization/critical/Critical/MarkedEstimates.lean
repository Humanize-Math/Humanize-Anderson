import Critical.MarkedRange
import Critical.TransitSparseIndexed

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance markedCalibrationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary



variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {γ κ : ℝ} {q : Seed.Plan γ} (e : Method q.setup)


variable {φ W d s m e}
open Alarm.Selection

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem indexed_channels {β : ℝ} {q : Seed.Plan β} (m : Method q.setup) (B : ℝ) :
    Gauge.IndexedChannels W φ m B := by
  intro A s w y h p hs
  exact h.indexed_channel p hs

theorem MarkedRuns.calibrated {hu : d.s.β ≤ 1/100000000} {H : ℝ}
    (h : MarkedRuns φ W d s m e B κ hu) (hc : Calibrated φ W d s m B H)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B)
    (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (h₃ : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hseed : SeedRange φ (Seed.copy W 0) (d.s.β/2) 2 B)
    (hseed₂ : SeedRange φ (Seed.copy W 0) (d.s.β/2/2) 2 B)
    (h₀ : Gauge.HeatSource W φ m B H) :
    HarmonicRuns φ W d s m e B κ hu :=
  h.calibrated_channels hc hB hT h₁ hhalf h₃ hseed hseed₂ h₀
    (indexed_channels _ _) (indexed_channels _ _) (indexed_channels _ _)

theorem MarkedEstimates.harmonic {α b β γ κ : ℝ} {p : Parameters α b β}
    {e : Parameters α b γ} (h : MarkedEstimates φ W p e κ)
    (hT : TalentiSharpSobolev4) :
    HarmonicEstimates φ W p e κ :=
  h.from_channels hT indexed_channels

end Critical.Trajectory.Chart
