import Critical.SpatialRestartSwitchAligned
import Critical.SpatialRestartSwitchSpec
import Critical.TransitArcJetTotal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSwitchApplyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcSwitchApplyTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 700000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)


open Tangent.Even
variable {i : ℕ}

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

def AlignedTurns (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b C A : ℝ) :=
  ∀ {s : Gauge W φ m B A} {x : State} {R u J y σ : ℝ} {v : Input}
    (h : s.Room (-A,x,0)), MeanPath.Interior (s.sample x) P R u →
    Trajectory.Body.Safe β J A x → s.FreeLevel x → s.Shot y → y ≤ -β*A →
    ‖x.2.1‖ ≤ 1 → 0 ≤ σ → ‖v‖ ≤ Real.exp (7*A)*σ →
    ∀ {j : ℕ}, j < s.grid.firstFace y → ∀ hj : j < s.grid.k, h.RawSwitch hj v σ b C →
    (∀ p : Ends, Bound (Seed.product P : Measure (ℕ → Ω)) 8
      ((h.heatedForm hj.le (s.grid.arc_right j) v) (Cubic.Warm.sample p)).value
        (1/radiusTime (s.grid.logPoint (j+1))^3)) →
    (∀ p : Ends, Bound (Seed.product P : Measure (ℕ → Ω)) 8
      ((h.heatedForm hj (s.grid.arc_left (j+1)) v) (Cubic.Warm.sample p)).value
        (1/radiusTime (s.grid.logPoint (j+1))^3)) →
    MatchedPair (Seed.product P : Measure (ℕ → Ω)) (h.heatedForm hj (s.grid.arc_left (j+1)) v)
      (h.heatedForm hj.le (s.grid.arc_right j) v) (radiusTime (s.grid.logPoint (j+1))) (b*A) σ

theorem aligned_turns
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ)
    (hu : β ≤ 1) (hm : m.Profiles) (hb : 0 < b) (hb' : 8*b < 3*β/4) :
    ∀ᶠ A in atTop, AlignedTurns W φ m B b C A := by
  obtain ⟨γ,hγ,hp⟩ := marked_panel q
  obtain ⟨D₁,hd⟩ := match_laws W φ m B C hm
  filter_upwards [hp,hd,JetCut.geometry q.beta,Board.switch_ready W φ m B,
    quiet_switches W φ m B hu hb',quiet_budgets hγ hb β D₁,quiet_budgets hγ hb β 0]
    with A he hd hg hr hq h₀ h₁ s x R u J y σ v h hi hx fr p hy hx' hσ hv l hl hj hm
  have hh := (s.grid.logPoint_mono (show l+1 ≤ s.grid.firstFace y from hl)).trans
    (p.arc.1.trans hy)
  have hπ := (hg hh ((hr s).2.2 h hj.le (s.grid.arc_right l)).start).circle
  rw [jump_clock hj] at hπ
  exact h.aligned_turn fr.around hj (hr s) (he h hj (hr s) hπ) h₀ h₁ hσ
    (mul_nonneg hb.le s.pos.le) (hq hi hx fr p hy h hl)
    (hd h hj fr.around hx' hσ hv hm)

end Room
end Gauge
end Critical.Shield.Method.Vary

