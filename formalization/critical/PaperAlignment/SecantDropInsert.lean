import PaperAlignment.SecantDropArc
import PaperAlignment.SecantDropCharge

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantDropInsertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

variable {hb : β ≤ 1/100000000} {j : ℕ} {σ Z κ W₀ : ℝ} {a U : Coordinates.Kinetic}
    {d : GridDrop.Rates β D₀ Z κ} {P₁ P₂ : Space Ω → UnitTorusOperator}

local notation "line₀" => secantPath p z c k i
local notation "b₀" => (v.chartStage j ∘ line₀)
local notation "b₁" => (v.chartStage (j+1) ∘ line₀)
local notation "s₀" => v.grid.t j
local notation "s₁" => v.grid.t (j+1)
local notation "large₀" => GridDrop.envelope β L
local notation "jump₀" => GridDrop.jump β L

theorem SecantWindow.drop_insert (v₀ : v.SecantWindow N J R T A K C H hb)
    (h : v.ZeroMassTrack J R T p z c)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hr : r ∈ Ioo (0:ℝ) 1) (hj : j < v.grid.k)
    (hc : (v.dropBudget d j hj).cost ≤ (jump₀)^2)
    (hw : Meter.Drop.LocalData (v.dropBudget d j hj) (v.grid.tiles j) μ₀
      (b₀) (b₁) r (s₀) (s₁) (chordAnchor p z k i) U P₁ P₂ σ (large₀))
    (h₁ : Meter.Mark P₁) (h₂ : Meter.Mark P₂)
    (hp : ∀ᵐ x ∂μ₀, HasDerivAt
      (fun t => Meter.reaction ((b₀) t) (s₀) (chordAnchor p z k i) x) (P₁ x) r)
    (hq : ∀ᵐ x ∂μ₀, HasDerivAt
      (fun t => Meter.reaction ((b₁) t) (s₁) (chordAnchor p z k i) x) (P₂ x) r) :
    Meter.Insertion μ₀ ((b₀) r) ((b₁) r) (s₁) (chordAnchor p z k i) U
      (Meter.changeScreen ((b₀) r) (s₀) (s₁) (chordAnchor p z k i) P₁) P₂ σ
      (large₀) (jump₀) := by
  obtain ⟨_,_,_,ha⟩ := v₀.drop_arc h hx hz hi hr hj
  exact ha.insert (v₀.localized h hi hr hj hc hw) h₁ h₂ hp hq

theorem secant_before_stop (v : Gauge W φ m B L) (y : ℝ) (p z : State) (c : ℝ → ℝ)
    (k i : ℕ) {j : ℕ} (hj : j ≤ v.grid.firstFace y) :
    v.stopTime y j = v.grid.t j ∧
    v.stoppedSample y p z c k i j = v.chartStage j ∘ secantPath p z c k i := by
  rw [stopTime,if_pos hj,stoppedSample,stopIndex,min_eq_left hj]
  exact ⟨rfl,rfl⟩

end Gauge
end Critical.Shield.Method.Vary
