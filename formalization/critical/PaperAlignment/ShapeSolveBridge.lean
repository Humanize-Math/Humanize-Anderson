import PaperAlignment.ShapeSolveWindows
import PaperAlignment.ShapeSolveInstallPair
import PaperAlignment.ShapeSolvePasses

/-! Reconstruct the physical two and three point prices from calibrated tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveBridgeOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}

open Tangent Gauge.Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {y : ℝ} (p : (F.pinned r₀).Shot y)

local notation "k₀" => F.grid.firstFace y
local notation "Op" => UnitTorusOperator
variable (h : (F.pinned r₀).Room w) (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u)
local notation "c₀" => h.contact p.bound p.arc
local notation "E₀" => h.safe (k₀)

open Lifts (MatrixData)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1



variable {σ g H M R : ℝ} {X : Bloc}

open Tangent.Match.ShapeSolve Tangent.Radii
variable {τ c : ℝ} {board₀ : Sensor ν₀ N A τ}
local notation "rad" => Tangent.Radii.radius N A τ
local notation "endIndex" => Tangent.Radii.count N A τ
local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => F.grid.firstFace (rtime i))
local notation "history" => shapeRecords h (rad 0) X

open Cubic.Warm
open Board (Reachable ReadySwitch)
variable {C M' J R' : ℝ} (board : Board (F.pinned r₀) w N τ M)
local notation "stage" => (F.pinned r₀)
local notation "stageRoom" => board.room.self_of_nhds



variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] Room.dual
variable (U V : ℕ → Bloc → (ℕ → Ω) → Op)
open Match.ShapeSolve
open Match
local notation "d₀" => shapeSensor board.room board.fit board.small U

/-- Raw tests at one annulus, including both sides of each insertion.
There is no assertion on a Fourier-row increment in these hypotheses. -/
def RawTests (X : Bloc) (j : ℕ) (g H c M' : ℝ) : Prop :=
  ∃ (Γ T : Type) (μ : MeasurableSpace Γ), letI := μ; ∃ (k : ℕ) (d : (stageRoom).RawMotion k Γ T) (a : ℝ), ShapeWindows board d a X j g H c M'

def Windowed (p : Tangent.Budget) (Z a b : ℝ) (Y : MatrixData) (c M' : ℝ) :=
  ∀ x, let X := Match.ShapeSolve.test p a b Y x
    ∀ j, ∀ hj : j < endIndex,
      let H := p.W j*(Readings.size Z x + peak p ((d₀).rows.series X))
      RawTests board X j p.g H c M' ∧
        (installed_pair board.room board.fit board.small U V hj X).Paid p.g H

theorem windowed_trials (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      ∀ {c M' J R' C : ℝ}, Reachable q N B τ c M' → MovingProbes m →
      w ∈ Plate β J A → 10*R' ≤ Cubic.allowanceScale N →
      Through ((F.pinned r₀).rolling (-w.1) w.2.1) P (-A/100) (2*R') →
      Cubic.LargeScale N → Cubic.Afford N → τ ≤ 1/400000 →
      ∀ (hr : Regime C N τ) (hg : 0 < w.2.1.2.1), w.2.1.2.1 ≤ 1 →
      ∀ hq : w.2.1.2.1^2*N ≤ 64,
      ∀ (U V : ℕ → Bloc → (ℕ → Ω) → Op) {Z a b : ℝ} {Y : MatrixData},
      let p := (hr.geometry board.fit hg hq).budget hr.ready
      0 ≤ Z → Windowed board U V p Z a b Y c M' →
      (shapeSensor board.room board.fit board.small U).Trials p Z a b Y := by
  filter_upwards [shape_windows W φ ψ m B,shape_switch_ready W φ ψ m B]
    with A ha hs F r₀ N τ M w board hl c M' J R' C hx hm hp hn' hy hn ht hu
      hr hg hg' hq U V Z a b Y p hz h
  let d := shapeSensor board.room board.fit board.small U
  have he := installed_faces board.room board.fit board.small U
  intro x X j hj H
  have hh : 0 ≤ H := d.weight_nn p x X hz hj.le
  obtain ⟨⟨Γ,T,μ,k,d',v,hw⟩,hp'⟩ := h x j hj
  letI : MeasurableSpace Γ := μ
  have h₀ := ha board hl d' hx hg.le hg' hh hn.one hw
  have h₁ := h₀.quote hj hr hx (hs F r₀) hm hg.le hg' hh hn.one hp hn' hy
  obtain ⟨h₂,h₃⟩ := h₁.passes board.room hm hj he hg.le hh hn ht hr hu
  exact ⟨h₂,h₃,_,hp'⟩

end ShapeGauges
end Critical.Shield.Method.Vary
