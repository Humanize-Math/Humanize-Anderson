import Critical.TransitArcTurnMatch
import Critical.TransitArcTurnStrong
import Critical.TransitArcJetMotion
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnSparseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcTurnSparseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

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
variable {U V : (ℕ → Ω) → Op} {c γ : ℝ}


variable {d₀ : Shot.MotionData s U} {d₁ : Shot.MotionData s V}


def SparseTurnLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b C A : ℝ) :=
  ∀ {s : Gauge W φ m B A} {x : State} {R u J y N σ : ℝ}
    (h : s.Room (-A,x,0)) (v : Input),
    MeanPath.Interior (s.sample x) P R u → Trajectory.Body.Safe β J A x →
    s.FreeLevel x → s.Shot y → y ≤ -β*A →
    1 ≤ N → N ≤ A → 0 ≤ σ → ∀ {j : ℕ}, j < s.grid.firstFace y →
    ∀ hj : j+1 < s.grid.k, h.MatchedSwitch (Nat.lt_of_succ_lt hj) v σ b C →
    h.LevelPrice (Nat.lt_of_succ_lt hj).le (s.grid.arc_right j) v b →
    h.LevelPrice hj.le (s.grid.arc_left (j+1)) v b →
    SmallChange ν₀ (h.heatedForm (Nat.lt_of_succ_lt hj).le (s.grid.arc_right j) v)
      (h.heatedForm hj.le (s.grid.arc_left (j+1)) v) (radiusTime (s.grid.logPoint (j+1))) N σ

theorem sparse_turn_laws [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ)
    (hu : β ≤ 1) (hb : 0 < b) (hb' : 8*(2*b) < 3*β/4) :
    ∀ᶠ A in atTop, SparseTurnLaw W φ m B b C A := by
  obtain ⟨γ,hγ,hp⟩ := marked_panel q
  filter_upwards [hp,JetCut.geometry q.beta,Board.switch_ready W φ m B,
    quiet_switches W φ m B hu hb',quiet_budgets hγ (by positivity : 0 < 2*b) β C,
    quiet_values W φ m B b,crossing_window hb]
    with A he hg hr hq h₀ hv ht s x R u J y N σ h v hi hx fr p hy hn hl hσ l hl' hj hm hx₀ hy₀
  let k := Nat.lt_of_succ_lt hj
  have h₁ := (s.grid.logPoint_mono (show l+1 ≤ s.grid.firstFace y from hl')).trans (p.arc.1.trans hy)
  have h₂ := hg h₁ ((hr s).2.2 h k.le (s.grid.arc_right l)).start
  have hπ := h₂.circle
  rw [jump_clock k] at hπ
  exact h.turn_small fr.around hj (hr s) hπ (hv s) (he h k (hr s) hπ) h₀ hσ
    (mul_nonneg hb.le s.pos.le) (hq hi hx fr p hy h hl') hm hx₀ hy₀ (ht hn hl)

variable [StandardBorelSpace Ω] [Nonempty Ω]

def TurnLaw (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B b C A : ℝ) :=
  ∃ D, MatchLaw W φ m B C D A ∧ TightSwitchLaw W φ m B b D A ∧ SparseTurnLaw W φ m B b D A

theorem turn_laws (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C : ℝ) (hp : m.Profiles)
    (hu : β ≤ 1) :
    ∀ᶠ A in atTop, TurnLaw W φ m B (β/32) C A := by
  obtain ⟨D₁,hm⟩ := match_laws W φ m B C hp
  have hb := q.beta
  have hs : 0 < β/32 := by positivity
  filter_upwards [hm,tight_switch_laws W φ m B D₁ hu hp hs (by linarith only [hb]),
    sparse_turn_laws W φ m B D₁ hu hs (by linarith only [hb])] with A he hf hg
  exact ⟨D₁,he,hf,hg⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
