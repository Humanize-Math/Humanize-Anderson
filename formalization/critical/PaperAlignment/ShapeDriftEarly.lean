import PaperAlignment.ShapeDriftShort
import PaperAlignment.ShapeDriftRisk
import PaperAlignment.ShapeSolveSupply
import PaperAlignment.ShapeSolveRelaySupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftEarlyOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000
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

open Match.ShapeSolve
open Board (PointRoom)
open Tangent.Match
local notation "d₀" => shapeSensor board.room board.fit board.small (upperValue board)
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "PT" => UnitTorus × UnitTorus
local notation "cell₀" => shapeCell board.room board.fit board.small
open Board Even

open Shot.Backheat Room

theorem drift_early_paid (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (family : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hgauge : ∀ᶠ M in atTop, Nonempty (ShapeGauges W φ ψ m B M))
    (hR : 0 < R) (hJ : 0 < J) (o : ℕ) (τ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {C : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    (board : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
    Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) → board.Pulses →
    board.SafeCost → board.Certified →
    ∀ (h : Regime C A τ) (hg : 0 < x.2.1) (hq : x.2.1^2*A ≤ 64)
      {a b : ℝ} {Y : MatrixData}, |a| ≤ A → |b| ≤ A → ‖Y‖ ≤ A →
    ∀ (v : Bloc) {j : ℕ} (hj : j < Tangent.Radii.count A A τ),
      let z := h.geometry board.fit hg hq
      let p := z.budget h.ready
      let X := Match.ShapeSolve.test p a b Y v
      let H := p.W j*(Readings.size z.size v + peak p
        ((shapeSensor board.room board.fit board.small (upperValue board)).rows.series X))
      0 ≤ H → Tangent.Radii.radius A A τ j ≤ Tangent.Radii.radius A A τ (j+1) →
      (Tangent.Radii.radius A A τ (j+1))^2/(Tangent.Radii.radius A A τ j)^2 ≤ A^(1/10000:ℝ) →
      (Tangent.Radii.radius A A τ j)^2 ≤ A^o*(F.pinned r₀).startTime →
      DriftRare board hj X H (greenChoice q).κ := by
  obtain ⟨C₀,hC₀,hE⟩ := Room.segment_supply_cold W φ ψ m hb family hT hh
    (by linarith only [hδ,q.beta]) hu hgauge hR hJ
  obtain ⟨d,hd⟩ := relay_supply W φ ψ m hb family.profiles (o+2) τ
  let D := 4+(o+2)+d
  filter_upwards [hE, shape_green_statistics (J:=J) (R:=R) W m B (greenChoice q) hC₀.le,
    hd M,early_risk D,eventually_ge_atTop (2:ℝ),eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential]
    with A he hs ha ht hn h₁ h₂ h₃ C F rₛ x board hw hv hpu hsa hc hr hg hq a b Y ε₁ ε₂ ε₃ v j hj z p X H hH hl hu hτ
  let s := F.pinned rₛ
  have hv' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  refine drift_early board hj hr hH hn (ht board.fit)
    (hs (he rₛ.property) board hw hv' hj hpu hl hu) ?_
  obtain ⟨hleft,hright⟩ := board.opening_window hj hu hτ
  intro t
  have he' {i : ℕ} (hi : i ≤ j+1) (hji : j ≤ i)
      (hs : F.grid.t (level s A τ i+1) ≤ A^(o+2)*F.grid.t 0) :
      Capped ((shapeSensor board.room board.fit board.small (upperValue board)).law (j+1))
        256 (driftEntry board hj hi X t) (A^D*H) := by
    have hh := board.level_open (hi.trans hj)
    obtain ⟨hf,hu,hk⟩ := ha board hw hj (board.level_le (hi.trans hj) hji hr) hh hs hsa
      (fun i _ => hc i) hr hg hq ε₁ ε₂ ε₃ v (k:=j+1) le_rfl
    have hS : (board.site (hi.trans hj)).S ≤ A^(o+2)*s.startTime :=
      ((board.room.self_of_nhds).shot_after hh (s.scheduled board.fit board.small (hi.trans hj)).arc).trans
        (hs.trans_eq (congrArg (fun t => A^(o+2)*t) s.grid.start))
    have hle := (shapeSensor board.room board.fit board.small (upperValue board)).le (j+1)
    exact drift_short board hle (hi.trans hj) (k:=j+1) hj X hS hH h₁ h₂ h₃ hk
      (hu.mono_measure hle) (hf.mono_measure hle) t
  rw [←driftEntry_lower board hj X t,←driftEntry_upper board hj X t]
  exact ⟨he' (Nat.le_succ j) le_rfl hleft,he' le_rfl (Nat.le_succ j) hright⟩

end ShapeGauges
end Critical.Shield.Method.Vary
end
