import PaperAlignment.ShapeArrayResult
import PaperAlignment.VaryCrossBase

/-! A standard run and the output of the moving single-run construction
suffice for cluster inclusion. -/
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

theorem CrossBase.membership (hb : p.CrossBase f A z J u)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (hα : 0 < α) {a h : ℝ} (hroute :
      ∃ (l : ℕ) (Z : ℕ → ℕ → Record.Box) (D : ℝ),
        RouteDirect φ W m B b l J a h r x c Z ∧ RouteApprox φ W x c Z α r D ∧
        ∀ᶠ j in atTop, ∀ᶠ n in atTop,
          let v := p.installed f A z J
          v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) (Z n (j+1))) j ∧
          v.LowError φ W d B s m (Z n) j ∧ v.WindowFacts φ W d B s m (Z n) j) :
    ∃ t, ν = Shape.laws φ W u t := by
  obtain ⟨hh,hc',hp,hseg,hc,_,κ,hκ,ht,ha⟩ := hb
  obtain ⟨l,Z,D,hd,hZ,hy⟩ := hroute
  exact array_result hw hν hpos hκ ht hc hh ha hseg hp hc' hd hα hZ hy

end Critical.Shield.Method.Vary.Batch
