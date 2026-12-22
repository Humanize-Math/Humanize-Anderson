import PaperAlignment.VaryOriginRoute
import PaperAlignment.VaryOriginPair

/-! Transfer of the terminal difference without choosing either base mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Batch
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1450000
set_option maxRecDepth 3700
set_option synthInstance.maxHeartbeats 128000
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ} {p : Batch W φ m B r k}
  {f : ∀ i, Option (Launch W i b)} {A H R T D κ γ u : ℝ} {z : Transit}
  {q : Plan γ} {e : Method q.setup} {Z : ℕ → ℕ → Record.Box} {i : ℕ → Cutoff}

open MatrixStart
variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}


theorem TwinBase.mass_spacing (hb : p.TwinBase f A z J u)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    {c' : ℕ → ℝ} {a a' : ℝ} {Z' : ℕ → ℕ → Record.Box}
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 (Shape.laws φ W u a)))
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 (Shape.laws φ W u a')))
    (hα : 0 < α) {l : ℕ}
    (h : OneRecord (p.installed f A z J) φ W d m B b l J A (|u|+1) α r x c Z)
    (h' : OneRecord (p.installed f A z J) φ W d m B b l J A (|u|+1) α r x c' Z')
    (hs : DuoSteps (p.installed f A z J) x c c' Z Z') :
    Tendsto (fun n => (c' n-c n)/(x n).i.width) atTop (𝓝 (a'-a)) := by
  obtain ⟨⟨D,hz⟩,hp⟩ := hb.cross_record hw h
  obtain ⟨⟨D',hz'⟩,hp'⟩ := hb.cross_record hw h'
  exact hs.marks hw hα hν hν' hw.normalized hb.1 rfl hb.2.1 hz hz' hp hp'

end Critical.Shield.Method.Vary.Batch
