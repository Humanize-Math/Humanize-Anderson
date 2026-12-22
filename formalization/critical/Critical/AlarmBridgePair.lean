import Critical.AlarmBridgeSide
import Critical.AlarmBridgeHold

/-! Pair the selected masses on the two comparison lines with the
ordinary transport on each physical trajectory. The mass at an end of
the strip need not equal the mass used to differentiate the fast coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 215000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow
open Trajectory (StripChain)
variable {A A' R T D₀ δ κ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {F G : State → Coordinates.Kinetic → Fast}

def Carried (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1)))
    (R T : ℝ) (p p' : Record.Box) (F G : State → Coordinates.Kinetic → Fast) (K κ : ℝ) : Prop :=
  ∀ y y', v.grounded R T p F y → v'.grounded R T p' G y' →
    ∃ (s : StripChain State (-(2*scale j)) (-(scale j))) (x : State),
      x.2 = (state (j+1) p').2 ∧ (s.node x s.n).2 = (state j p).2 ∧
      ∃ M f, s.Carrier x y y' M f K κ

theorem Carried.held (h : Carried v v' R T p p' F G K κ) {y y' : Fast}
    (hy : v.grounded R T p F y) (hy' : v'.grounded R T p' G y') :
    Secant.Held y y' K (scale j) κ := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h y y' hy hy'
  exact hh.held (scale_pos j)

structure Edges (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1)))
    (R T : ℝ) (p z p' z' : Record.Box) (F G : State → Coordinates.Kinetic → Fast)
    (K δ κ : ℝ) : Prop where
  lower : v.SideControl R T p z F K (scale j) δ
  upper : v'.SideControl R T p' z' G K (scale j) δ
  first : Carried v v' R T p p' F G K κ
  second : Carried v v' R T z z' F G K κ

theorem Edges.comparison (h : Edges v v' R T p z p' z' F G K δ κ)
    (w : v.Region J R A D₀ T) (w' : v'.Region J R A' D₀ T)
    (a : Ends β D₀ j p z) (a' : Ends (β/2) D₀ (j+1) p' z')
    (hk : 1 ≤ K) (hn : 2 ≤ scale j) (hd : 32*D₀ ≤ scale j) :
    Comparison (firstChange j p z) (firstChange (j+1) p' z')
      (secondChange p z) (secondChange p' z') K (scale j) δ κ := by
  have he : scale (j+1) = 2*scale j := (scale_succ j).trans (mul_comm _ _)
  have hl : scale j ≤ scale (j+1) := scale_mono (Nat.le_succ j)
  obtain ⟨x,y,hx,hy,h₁⟩ := h.lower.line w a hn hk le_rfl (hl.trans he.le) hd κ
  obtain ⟨x',y',hx',hy',h₂⟩ := h.upper.line w' a' hn hk hl he.le (hd.trans hl) κ
  exact ⟨x,x',y,y',0,h₁,h₂,h.first.held hx hx',h.second.held hy hy'⟩

end Gauge
end Critical.Shield.Method.Vary

