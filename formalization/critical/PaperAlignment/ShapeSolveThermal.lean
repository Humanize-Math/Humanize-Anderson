import PaperAlignment.ShapeSolveRecords

/-! Open arcs together with the actual grid changes yield a thermal increment. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveThermalOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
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


local notation "history" => shapeRecords h σ X

include hw in
theorem shape_thermal (hm : MovingProbes m) {r t D : ℝ} {i : ℕ} {J : ℕ → ℝ}
    (hi : r ∈ F.grid.arc i) (hj : t ∈ F.grid.arc j)
    (hs : r ≤ t) (hn : i ≤ j) (hk : j ≤ F.grid.k) (hD : 0 ≤ D)
    (hf : ∀ l ∈ Set.Icc i j, ∀ b ∈ F.grid.arc l, b ∈ Set.Icc r t →
      Cubic.ThermalVariation (Cubic.force ν₀ (Readout.reference h.data) b (history l b))
        (radiusTime b) (radiusTime b) D)
    (hc : ∀ l ∈ Set.Ico i j, let x := F.grid.logPoint (l+1)
      Cubic.ThermalVariation (Cubic.paired ν₀ (history (l+1) x) - Cubic.paired ν₀ (history l x))
        (radiusTime x) (radiusTime x) (J l*D)) :
    Cubic.ThermalVariation (Cubic.paired ν₀ (history j t) - Cubic.paired ν₀ (history i r))
      (radiusTime r) (radiusTime t) (Cubic.fare J i j r t*D) := by
  let Y := fun l u => Cubic.paired ν₀ (history l u)
  refine Cubic.mesh_thermal (Y:=Y) (Alarm.Mass.pos _).le F.grid.logPoint_mono hi hj hs hn ?_ ?_
  · intro l hl b c hbc ht hu
    refine Cubic.ThermalVariation.integrate hbc (Alarm.Mass.pos _) (Alarm.Mass.pos _).le hD
      (V:=fun x => Cubic.force ν₀ (Readout.reference h.data) x (history l x))
      (fun x hx k => shape_signal h hw hm (hl.2.trans hk) (ht hx) σ X k) ?_
    intro x hx
    exact (hf l hl x (ht hx) (hu hx)).shrink
      (Cubic.time_order (hu hx).1) (Cubic.time_order (hu hx).2)
  intro l hl
  exact (hc l hl).shrink
    (Cubic.time_order (hi.2.trans (F.grid.logPoint_mono (Nat.succ_le_succ hl.1))))
    (Cubic.time_order ((F.grid.logPoint_mono hl.2).trans hj.1))

end ShapeGauges
end Critical.Shield.Method.Vary
