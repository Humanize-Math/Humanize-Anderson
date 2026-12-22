import Critical.TransitArcPrefixReading
import Critical.TransitArcPrefixRegular
import Critical.FastPhysicalTable


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance prefixTimeRegularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {y : ℝ} {a : Coordinates.Kinetic}
local notation "τ" => RealAxis.HeatSymbol.time

theorem Shot.gap_prefix (g : s.Shot y) (hx : Inside N x) (h : ‖kinetic x‖ ≤ β/1024)
    (ha : ‖a‖ ≤ β/1024) :
    Meter.Safe (s.gridPhase (s.grid.firstFace y) x) (τ (-y)) a (τ (-y)/(β/2)) := by
  let r := s.room_end hx h
  have hn : matrixCube r.data.G (β/1024) := by rw [r.point_eq.2.2]; exact Trajectory.Body.cube x h
  have hb : β ≤ 1 := by linarith only [q.short]
  rw [r.gridPhase_eq]
  let hy := s.grid.onArc g.bound g.arc
  refine Meter.safe_of_lower (RealAxis.HeatSymbol.time_pos _) q.beta hb s.step r.cube hn ha ?_
  exact fun z => r.lower g.bound (restore W z) _ hy.before hy.after

theorem prefix_track (g : v.Shot y)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k) :
    ∃ M J C : ℝ, Meter.Regular (v.samplesAt (v.grid.firstFace y) p z c k i)
      (τ (-y)) (anchor p z k i) M J C := by
  obtain ⟨_,J,C,h⟩ := v.grid_regular g.bound e w hT hs hc hd hi
  refine ⟨τ (-y)/(β/2),J,C,?_,h.nonneg,h.rate,h.bound,h.compare⟩
  intro u hu
  have hu' := segment_mem hi hu
  have hb : β ≤ 1 := by linarith only [q.short]
  have hv := e.safe w hb hT (lt_add_one T) (_,_) ⟨hu',Ioo_subset_Icc_self (hd _ hu')⟩
  exact g.gap_prefix v hv.toInside (hv.small.trans hs) ((at_node e hi).trans (w.small.trans hs))

end Gauge
end Critical.Shield.Method.Vary
