import Critical.PausedRuns
import Critical.SlotRawRuns
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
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


def PausedRawRuns (B γ κ Kₚ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop,
    PausedRunsWith φ W d s m B κ Kₚ hu
      (fun J V r => SlotRawTests φ W d s m B J V γ R T r.c κ)

variable {φ W d s m}
open Alarm.Selection

theorem PausedRawRuns.slot {hu : d.s.β ≤ 1/100000000} {H Kₚ : ℝ}
    (h : PausedRawRuns φ W d s m B γ κ Kₚ hu)
    (hc : Calibrated φ W d s m B H) (hclip : Alarm.OffBall.Clipping W φ (2*H) B)
    (h₁ : Alarm.OffBall.Clipping W φ 64 B) (hhalf : Alarm.OffBall.Clipping W φ H (B/2))
    (hslot : Alarm.OffBall.Clipping W φ
      (64*(Gauge.Board.plateDepth (Gauge.Board.frozenExponent s m.H Kₚ)).val) B)
    (hjets : CommonDecision W φ m B)
    (hwidth : Gauge.slotWidth W φ m B Kₚ ≤ m.C)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 Kₚ)
    (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (h₂ : SeedRange φ (Seed.copy W 0) d.s.β 2 B) :
    SlotRawRuns φ W d s m B γ κ hu :=
  h.mono fun _ hr => hr.mono fun _ ht =>
    ht.slot hc hclip h₁ hhalf hslot hjets hwidth hloc hB hT (gate_gauges m hc.step h₂)

end Critical.Trajectory.Chart

