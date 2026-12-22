import PaperAlignment.VaryCrossTwinSelect
import PaperAlignment.VaryLaunchRuns
import PaperAlignment.VaryOriginChoose
import PaperAlignment.VaryCrossTwinComplete

/-! Synchronize the canonical and moving paths at the level of the
prepared flight. The two signal thresholds are both paid before the
common rule and all of its measured fields are selected. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open MatrixStart

structure DuoData (B : ℝ) (b : MassBox φ) (J A : ℝ) (r : Rules) (z : Batch.Transit)
    (rates : Contact.Rates) (e : Method.TailRange) : Prop where
  beta : d.s.β ≤ 1/100000000
  gap : s.δ ≤ d.s.β
  step : d.s.β ≤ 10*s.δ
  height : 103 < m.H
  family : Nonempty (Alarm.Family m)
  ready : m.ReadyBasis φ (2+1) B
  fixed : FixedRange φ W d 2 B
  exit : ExitRange φ W (d.s.β/2/2) B
  quarter : ∀ J : ℝ, ∃ e : Method.TailRange,
    Method.PeelControl W φ s.half.half m.half.half 2 B J rates e ∧
    ∀ K : ℝ, 1 < (d.s.β/2/2/6)^(1/4:ℝ)*K → Method.PrefixMode W φ s.half.half m.half.half 2 B J K rates
  scan : Outer.threshold φ + 1 ≤ b.M ∧ Batch.ScanSize φ d.s.β rates b.B
  box : b.M < J
  width : 6*b.B ≤ A
  size : 100 < 2*b.B
  tilt : Method.Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12)
  lens : LensWindow W φ m B J b.B α r
  stage : ∀ᶠ N in atTop, GateStage W φ m B J b.B A (4+2*|u|) N r
  windows : ∀ᶠ N in atTop, GateWindow W φ m B J (2*b.B) N
  half : ∀ᶠ N in atTop, GateWindow W φ m.half B J b.B N
  halfWide : ∀ᶠ N in atTop, GateWindow W φ m.half B J (2*b.B) N
  sight : ∀ᶠ N in atTop, GateSight W φ m B J b.B N r ∧ GateSight W φ m.half B J b.B N r
  rate : 8*(2*z.σ) < min (r.c/2) (d.s.β/120)
  small : 20*α ≤ 1
  localTest : ∀ᶠ N in atTop, r.Local N
  gain : ∀ᶠ N in atTop, Gain W φ m B J b.B A N r
  gates : ∀ᶠ N in atTop, GateRays W φ m B J b.B N r
  ridge : ∃ H, ∀ᶠ N in atTop, ∀ w : Gauge W φ m B N, w.Ridge J (8*b.B) H
  gauges : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N)

def DuoRoutes (B : ℝ) (x : ℕ → VaryEndpoint.Frame) (c c' : ℕ → ℝ) : Prop :=
  ∃ (b : MassBox φ) (J A : ℝ) (r : Rules) (k : ℕ)
    (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (z : Batch.Transit)
    (rates : Contact.Rates) (e : Method.TailRange),
    let v := p.installed f A z J
    p.TwinBase f A z J u ∧ DuoData φ W u d s m B b J A r z rates e ∧
    ∀ᶠ l in atTop, ∃ Z Z' : ℕ → ℕ → Record.Box,
      Duo v φ W d m B b l J A (|u|+1) r x c c' Z Z' ∧
      OneRecord v φ W d m B b l J A (|u|+1) α r x c Z ∧
      OneRecord v φ W d m B b l J A (|u|+1) α r x c' Z'

end Critical.Trajectory.Chart
