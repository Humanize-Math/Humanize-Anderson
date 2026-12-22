import PaperAlignment.ShapeArrayBase
import PaperAlignment.VaryOriginData

/-! Two comparisons with the same standard chart. -/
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


theorem TwinBase.cross_record (hb : p.TwinBase f A z J u)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    {l : ℕ} (h : OneRecord (p.installed f A z J) φ W d m B b l J A (|u|+1) α r x c Z) :
    (∃ D, RouteApprox φ W x c Z α r D) ∧
    (p.installed f A z J).CrossPair φ (Seed.copy W 0)
      (fun n => VaryEndpoint.normalize (x n).i (x n).G) Z := by
  obtain ⟨hh,_,hp,hseg,hc,_,κ,hκ,ht,ha⟩ := hb
  obtain ⟨D,hd,hZ,hy⟩ := h
  exact ⟨⟨D,hZ⟩, array_section hw.normalized hκ ht.original hc hh ha hseg hp (hZ.cross_trace hw) hy hd⟩

end Critical.Shield.Method.Vary.Batch
