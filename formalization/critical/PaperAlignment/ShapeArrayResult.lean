import PaperAlignment.ShapeCrossOutput
import PaperAlignment.ShapeArraySection
import PaperAlignment.ShapeArrayCross
import PaperAlignment.VaryCrossRoute
import PaperAlignment.VaryEndpointRouteSync

/-! Identification of a positive cluster law from the two individual
runs. There are no assumptions on pairs of records across the two runs. -/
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
  {l : ℕ} {a h : ℝ}

theorem moving_array_meter (hd : RouteDirect φ W m B b l J a h r x c Z)
    (ht : TraceTests W φ m e B J b.B R T r κ) (D : ℝ) (hD : 0 < D) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, RegularEdge d.s.β D j (Z n) →
      DirectMeter W φ e B R T (24*κ) j (Z n) := by
  have hb : d.s.β ≤ 1 := by linarith only [s.short]
  filter_upwards [hd,ht D hD,scale_tendsto.eventually (narrow_eventually r s.beta hb h)]
    with j hj ⟨F,hF⟩ hnar
  filter_upwards [hj] with n ⟨w,hw,h₁,h₂,h₃,h₄,h₅⟩
  exact hw.route_direct h₁ h₂ h₃ hnar hF h₄ h₅

theorem array_result
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (hκ : 0 < κ)
    (ht : CoordinateControl W φ m B J b.B r κ)
    (hc : p.Courses f A J H u)
    (hh : (p.installed f A z J).SinglePath u)
    (ha : p.DualReach f A z J κ)
    (hseg : ∀ᶠ j in atTop, (p.installed f A z J).EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hp : ∀ U, 0 < U → p.BandRegistered f A z J u U ∧ p.JointRecord f A z J u U ∧
      (p.installed f A z J).Accurate φ W d B s m u U)
    (hc' : (Trajectory.scheme ((p.installed f A z J).model φ (Seed.copy W 0))
      φ (Seed.copy W 0) u).Approximation)
    (hd : RouteDirect φ W m B b l J a h r x c Z)
    (hα : 0 < α) (hZ : RouteApprox φ W x c Z α r D)
    (hy : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      let v := p.installed f A z J
      v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) (Z n (j+1))) j ∧
      v.LowError φ W d B s m (Z n) j ∧ v.WindowFacts φ W d B s m (Z n) j) :
    ∃ t, ν = Shape.laws φ W u t := by
  let i := fun n => VaryEndpoint.normalize (x n).i (x n).G
  have hi : Tendsto i atTop (Cutoff.approach u) := hw.normalized
  have hpair : (p.installed f A z J).CrossPair φ (Seed.copy W 0) i Z := by
    rcases ht with ht|ht
    · exact array_cross hi hκ (ht.readings hκ) hc hh ha hseg hp (hZ.cross_trace hw) hy
        (fun ht => moving_array_meter hd ht)
    exact array_section hi hκ ht hc hh ha hseg hp (hZ.cross_trace hw) hy hd
  obtain ⟨s',ι,hι,hh'⟩ := hZ.cross_choose hw hα hν hi hh rfl hc' hpair
  let v := p.installed f A z J
  obtain ⟨t,he⟩ := Shape.canonical_mass (W := Seed.copy W 0)
    (c := fun n => (v.plan (i (ι n))).base+(i (ι n)).width*s')
    (hi.comp hι.tendsto_atTop) hh' hpos
  exact ⟨t,he.trans (congrFun ((Shape.family φ (Seed.copy W 0) u).independent
    (Shape.family φ W u)) t)⟩

end Critical.Shield.Method.Vary.Batch
