import PaperAlignment.ShapeDriftEntry
import PaperAlignment.ShapeMovedFull
import Critical.TransitArcGreenEarly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftShortOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {p o k : ℕ}

theorem drift_packed {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc) (hp : p ≠ 0)
    (hS : (board.site hj).S ≤ A^o*(stage).startTime) {D : ℝ} (hd : 0 ≤ D)
    (hb : ‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ D)
    (hT : Even.Capped μ p (inputJet (stageRoom) (rad 0) X (indices j)) (D/(stage).startTime))
    (hU : Even.Capped μ p (fedValue board hk X (indices j)) (D/(stage).startTime)) :
    Even.Capped μ p (Move.current board hj hk X) ((4/β^2 / (board.site hj).S)*(orbital (stage) o *D)) := by
  let a := board.site hj
  let V := forward (rad 0) w.2.1.2.1 X
  have hu : a.S ≤ 1 := under ((board.radius_upper hj).trans (by linarith only [(stage).pos]))
  have hi := a.positive
  have h₁ := (stage).pos
  have h₂ := q.beta
  have h₃ := q.setup.bound
  have h₄ := (stage).startTime_pos
  let E := 8*(β+q.setup.potential*A^o+1)
  have he : 0 ≤ E*D := by unfold E; positivity
  have h₅ : 8*(β+q.setup.potential/(stage).startTime*a.S+1)*‖kinetic V.2.1‖ ≤ E*D := by
    refine mul_le_mul ?_ hb (norm_nonneg _) (by unfold E; positivity)
    have hh : q.setup.potential/(stage).startTime*a.S ≤ q.setup.potential*A^o :=
      (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/(stage).startTime)).trans_eq
        (by field_simp;ring)
    unfold E
    linarith only [hh]
  obtain ⟨Y,hY,hy⟩ := hT.add hU hp
  have h₆ := (((Even.Bound.constant (le_of_eq (Real.norm_of_nonneg he))
    (μ:=ν₀)).mono_measure hμ).add (hY.scale a.S) hp).scale (4/β^2/a.S)
  rw [Real.norm_of_nonneg hi.le,Real.norm_of_nonneg (by positivity : 0 ≤ 4/β^2/a.S)] at h₆
  have h₇ : a.S*(D/(stage).startTime + D/(stage).startTime) ≤ 2*A^o*D := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨_,h₆.mono (mul_le_mul_of_nonneg_left (le_trans (add_le_add_left h₇ _)
    (le_of_eq ?_)) (by positivity)),?_⟩
  · unfold E orbital;ring
  filter_upwards [hy] with z hz
  change ‖Move.current board hj hk X z‖ ≤ (4/β^2/a.S)*(E*D+a.S*Y z)
  rw [Move.current_eq board hj hk X z]
  let r := (stage).scheduled board.fit board.small hj
  refine (Reading.short_sandwich a z hu ((stageRoom).bounded r.bound (restore W z))
    V.2.1 (totalMotion board hk X (indices j) z)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add h₅ (mul_le_mul_of_nonneg_left hz hi.le))
    (by positivity)


variable {D₁ : ℕ}

theorem drift_short {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : Bloc)
    (hS : (board.site hj).S ≤ A^o*(stage).startTime) (hd : 0 ≤ H)
    (hR : Reading.report_bound.choose ≤ A) (hβ : 3*(4/β^2) ≤ A) (hq : q.setup.potential ≤ A)
    (hb : ‖kinetic (forward (rad 0) w.2.1.2.1 X).2.1‖ ≤ A^D₁*H)
    (hT : Even.Capped μ 256 (inputJet (stageRoom) (rad 0) X (indices j)) (A^D₁*H/(stage).startTime))
    (hU : Even.Capped μ 256 (fedValue board hk X (indices j)) (A^D₁*H/(stage).startTime))
    (p : PT) :
    Even.Capped μ 256 (fun z => Reading.report (board.site hj).positive (Move.current board hj hk X z) p)
      (A^(4+o+D₁)*H) := by
  have ha := (stage).pos
  have ht := (board.site hj).positive
  have hβ' := q.beta
  have hu : (board.site hj).S ≤ 1 := under ((board.radius_upper hj).trans (by linarith only [(stage).pos]))
  have hY := drift_packed board hμ hj hk X (by decide : (256:ℕ) ≠ 0) hS (by positivity) hb hT hU
  have hc := Reading.report_bound.choose_spec.1
  refine Even.Capped.mono (hY.weighted (mul_nonneg hc ht.le) ?_) ?_
  · exact .of_forall fun z => Reading.report_bound.choose_spec.2 ht hu _ _
  have hv : 4/β^2 ≤ A := by linarith only [hβ,ha]
  have hw := orbital_nn (stage) o
  rw [←mul_assoc (Reading.report_bound.choose * _),show
    Reading.report_bound.choose * (board.site hj).S * (4/β^2 / (board.site hj).S) =
    Reading.report_bound.choose * (4/β^2) by field_simp;ring]
  refine (mul_le_mul (mul_le_mul hR hv (by positivity) ha.le)
    (mul_le_mul_of_nonneg_right (orbital_upper (stage) hq o) (by positivity)) (by positivity)
    (by positivity)).trans_eq ?_
  simp only [pow_add]
  ring


end ShapeGauges
end Critical.Shield.Method.Vary
end
