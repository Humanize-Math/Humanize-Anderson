import Critical.RowBalanceRuns
import Critical.TransitArcPrefixForcesBounds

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


def ArcForceTests (B J V γ R T c κ : ℝ) : Prop :=
  (∀ᶠ N in atTop, Batch.VisitSigned W φ m B J V γ N c κ) ∧
  ∃ δ ξ, 0 < δ ∧ δ < 1/200 ∧ 0 < ξ ∧ 2*ξ+δ < 1/2 ∧
    Batch.PrefixForcesBounds W φ m B γ R T δ ξ

def ArcForceRuns (B γ κ : ℝ) (hu : d.s.β ≤ 1/100000000) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop,
    ColumnRunsWith φ W d s m B κ hu
      (fun J V r => ArcForceTests φ W d s m B J V γ R T r.c κ)

variable {φ W d s m}
open Alarm.Selection

theorem ArcForceRuns.rows {H : ℝ} {ht : d.s.β ≤ 1/100000000}
    (hs : ArcForceRuns φ W d s m B γ κ ht) (hc : Calibrated φ W d s m B H)
    (hγ : 0 < γ) (hu : γ ≤ 1/1000) :
    RowBalanceRuns φ W d s m B γ κ ht := by
  refine hs.mono fun R hR => (hR.and_eventually (eventually_gt_atTop (0:ℝ))).mono ?_
  rintro T ⟨h₀,hpos⟩
  apply h₀.map_finish
  rintro J V r ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',hg⟩
  exact ⟨hm,δ,ξ,hδ,hδ',hξ,hξ',hg.row hc.family.some.half.moving ht hγ hu hpos hδ'⟩

end Critical.Trajectory.Chart
