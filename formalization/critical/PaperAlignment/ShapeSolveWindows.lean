import PaperAlignment.ShapeSolveLocal
import PaperAlignment.ShapeSolveTravel

/-! Reconstruct the physical two and three point prices from calibrated tests. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveOpeningsOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 295000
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
variable {k : ℕ} {Γ T : Type} [MeasurableSpace Γ]

def ShapeWindows (d : (stageRoom).RawMotion k Γ T) (a : ℝ) (X : Bloc) (j : ℕ)
    (g H c M' : ℝ) :=
  (∀ l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ F.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) → ∀ hl : l ≤ F.grid.k,
      Openings W (shapeAdjusted (stageRoom) (d.response l) a hl hx (rad 0) X) N τ c M'
        (radiusTime b) g H (Cubic.Warm.reach N)) ∧
  ∀ l ∈ Set.Ico (indices j) (indices (j+1)), ∀ hl : l < F.grid.k,
    let t := F.grid.logPoint (l+1)
    let U := shapeHeated (stageRoom) hl.le (F.grid.arc_right l) (rad 0) X
    let V := shapeHeated (stageRoom) hl (F.grid.arc_left (l+1)) (rad 0) X
    let U' := shapeAdjusted (stageRoom) (d.response l) a hl.le (F.grid.arc_right l) (rad 0) X
    let V' := shapeAdjusted (stageRoom) (d.response (l+1)) a hl (F.grid.arc_left (l+1)) (rad 0) X
    Openings W U' N τ c M' (radiusTime t) g H (Cubic.Warm.reach N) ∧
    Openings W V' N τ c M' (radiusTime t) g H (Cubic.Warm.reach N) ∧
    Openings W (rotatedSwitch Set.univ U V U' V') N τ c M' (radiusTime t)
      g H (insertionRate N*g^2)


theorem shape_windows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {N τ M : ℝ} {w : Input}
      (board : Board (F.pinned r₀) w N τ M), A/2 ≤ -w.1 →
      ∀ {k : ℕ} {Γ T : Type} [MeasurableSpace Γ]
        (d : board.room.self_of_nhds.RawMotion k Γ T) {a g H c M' : ℝ} {X : Bloc} {j : ℕ},
      Reachable q N B τ c M' → 0 ≤ g → g ≤ 1 → 0 ≤ H → 1 ≤ Cubic.allowanceScale N →
      ShapeWindows board d a X j g H c M' → LocalTests board X j g H := by
  filter_upwards [shape_travel_all W φ ψ m B,shape_crossing W φ ψ m B]
    with A ha hb F r₀ N τ M w board hl k Γ T _ d a g H c M' X j hx hg hu hh hn p
  let h := board.room.self_of_nhds
  refine ⟨?_,?_⟩
  · intro l hr b ht hq hj
    obtain ⟨_,hk⟩ := board.accepted_slice hx hj ht
    obtain ⟨e',hp,_⟩ := ha (r₀:=r₀) (s:=F.pinned r₀) h hl d hj ht
    exact ⟨d.response l,a,e',hp,hk.valid (p.1 l hr b ht hq hj) hg hh⟩
  intro l hr hj
  obtain ⟨_,hk⟩ := board.accepted_slice hx hj.le (F.grid.arc_right l)
  obtain ⟨h₁,h₂,h₃⟩ := p.2 l hr hj
  obtain ⟨he,hf⟩ := (hk.changed h₁ h₂ h₃ hg hu hh).costs hg hu hh hn
  have h₄ := shape_calibrated (F:=F) (r₀:=r₀) h board.room (d.response l) a hj.le (F.grid.arc_right l)
    (Tangent.Radii.radius N A τ 0) X
  have h₅ := shape_calibrated (F:=F) (r₀:=r₀) h board.room (d.response (l+1)) a hj (F.grid.arc_left (l+1))
    (Tangent.Radii.radius N A τ 0) X
  obtain ⟨hp,hq⟩ := Cubic.Warm.simultaneous (by intro G D C hG hD; exact hb (r₀:=r₀) (s:=F.pinned r₀) h hl d hj hG hD) h₄ h₅ MeasurableSet.univ he
  exact ⟨hp,hq.trans_le hf⟩

end ShapeGauges
end Critical.Shield.Method.Vary
