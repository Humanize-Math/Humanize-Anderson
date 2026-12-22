import PaperAlignment.ShapeMovedAxis
import PaperAlignment.ShapeMovedAperture

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedFreshOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "j₀" => F.grid.firstFace (-Critical.Budget.a*A)


namespace Move
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ENNReal ScoreNoise ContinuousMap
open Board
open Tangent.Even Even.Pieces
variable {k i : ℕ} {K : ℝ}
local notation "endLevel" => Seed.Mesh.firstFace (Gauge.grid (F.pinned r₀)) (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A τ j
local notation "lag" => lattice N A τ (j+1)
local notation "L₁" => annulus N τ
local notation "C₁" => FreeSum.Cell (ord)
local notation "PT" => UnitTorus × UnitTorus
local notation "rₓ" => Tangent.Radii.radius N A τ 0
local notation "restart₀" => installed_pair board.room board.fit board.small
  (upperValue board) (oldValue board)
local notation "μ₀" => Sensor.law (d₀) (j+1)
local notation "site" => shapeCell board.room board.fit board.small
local instance movedFreshSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance movedFreshBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open FreeSum LinearFlow TwoLoop.Physical Room Shot
open Trajectory (direction)
open TwoLoop.Return.Difference
local notation "c₁" => 256*(1+|M|)
local notation "ℓ₀" => M*Real.log N
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {l n r o : ℕ} {L : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ]
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "Dᵣ" => UnitTorusDomain
local notation "ρ₀" => TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)

open Metric
local instance movedFreshVolume : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


open Shot.Backheat Shot.Thermal Shot Cubic.Warm Room
theorem fresh_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ A in atTop, ∀ {J C : ℝ} {w : Input} {F : ShapeGauges W φ ψ m B A} {rₛ : Shape}
      (board : Board (F.pinned rₛ) w A τ M),
      w ∈ Plate β J A → Regime C A τ → board.DriftReserve →
      board.RowBudget → Payment board → 100 ≤ Real.log A → cellPrice A M ≤ A → M*Real.log A ≤ A →
      (ν₀).real board.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count A A τ) {X : Bloc} {H : ℝ},
      Full board X 256 H (historyExponent m+52) →
      ‖forward (Tangent.Radii.radius A A τ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      Shot.factor A (Tangent.Radii.radius A A τ 0) w.2.1.2.1 X ≤ Real.exp (8*A)*H →
      MovingProbes m → 4*A^260 ≤ Real.exp A → OffAxis board hj X H →
        FreshRows board hj X H ∧ RemoteRoot board hj X H := by
  filter_upwards [shape_aperture W φ ψ m B M hτ ht,
    segment_background W φ ψ m B, eventually_ge_atTop (16384:ℝ),eventually_ge_atTop (200*Real.pi)]
    with A hp hb hn hπ J C w F r₀ board hw hg hres hq hr hℓ hc hl hμ j hj X H hh hf hσ hmv hbig hm
  obtain ⟨hnear,h₂⟩ := hp board hw hg hres hj.le X
  have ha := hn.trans board.fit.low
  have hv' : (Tangent.Radii.order A A τ j : ℝ) ≤ Real.exp (2*A) :=
    (board.fit.order_high hℓ hj).trans (Real.exp_le_exp.mpr (by linarith only [ha]))
  have h₁ := (board.scheduled_radius hg hj.le).2.2
  have h₁' : A^11*Real.sqrt ((F.pinned r₀).grid.t (level (F.pinned r₀) A τ j+1)) ≤ 2*A^11*Tangent.Radii.radius A A τ j := by
    refine (mul_le_mul_of_nonneg_left h₁ (by have := F.pos; positivity : 0 ≤ A^11)).trans_eq ?_
    ring
  have h₁'' := hnear _ h₁'
  have h₃ : Alarm.Thermal.Slender (Real.log (Tangent.Radii.radius A A τ j)) := by
    have hu := board.radius_upper hj.le
    refine ⟨Real.exp_le_one_iff.mpr (by linarith),?_⟩
    rw [←neg_neg (Real.log _),Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (-(Real.log (Tangent.Radii.radius A A τ j))),hπ,hu,board.fit.low]
  have hn' : 64 ≤ A := by linarith
  refine ⟨?_,remote_root board hj hq hr hh hf hn' hc hμ h₂ hσ hm hg hmv⟩
  intro hg' t
  exact ⟨hb board hj hg' t hg hw h₃ hv',
    fun i => belt_small board hj hg' t i hq hr hh hf hn' hc hv' hbig hμ h₂ hσ (fun p h₁ h₂ => (hm p h₁ h₂).2),
    span_far board hj hg' t hq hr hh hf hn hc hl hv' hμ h₁'' h₂ hσ⟩


end Move
end ShapeGauges
end Critical.Shield.Method.Vary
end