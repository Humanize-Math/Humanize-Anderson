import PaperAlignment.ShapeMovedShelter
import PaperAlignment.ShapeJumpGoal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftCareOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def DriftWork (K : ℝ) (D : ℕ) (c : ℝ) (hr : Regime C N τ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2 * N ≤ 64) : Prop :=
  let g := w.2.1.2.1
  let z := hr.geometry board.fit hg hq
  let p := z.budget hr.ready
  let d := shapeSensor board.room board.fit board.small (upperValue board)
  ∀ a b Y, Centered d.rows (Real.exp A) (K*(g^2)^2) (K/200*g^2) a b Y →
    d.Initial p z.size a b Y →
    ∀ x, let X := Match.ShapeSolve.test p a b Y x
      ∀ j, ∀ hj : j < Tangent.Radii.count N A τ,
        let H := p.W j*(Readings.size z.size x + peak p (d.rows.series X))
        ‖forward (Tangent.Radii.radius N A τ 0) g X‖ ≤ Real.exp (13*A)*H →
        let t := installed_pair board.room board.fit board.small (upperValue board) (oldValue board) hj X
        X ≠ 0 →
          (∀ y, eLpNorm (t.drift y) 128 (d.law (j+1)) ≤ ENNReal.ofReal (Sensor.reserve N H)) ∧
          (∀ p : PT, Capped (board.pointLaw (j+1)) 128 (fun z =>
            Reading.report (board.site hj.le).positive (Move.current board hj.le (k:=j+1) hj X z) p)
              (N^(1/100:ℝ)*H)) ∧
          (∀ hj' : j+1 < Tangent.Radii.count N A τ, Move.ShelterBound board hj' X (N⁻¹*H) D c)

def CareSchedule (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup)
    (B J R C K τ M : ℝ) (D : ℕ) (c : ℝ) : Prop :=
  ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {x : State}
    (d : Board (F.pinned r₀) (-A,x,0) A τ M)
    (hr : Regime C A τ) (hg : 0 < x.2.1) (hq : x.2.1^2 * A ≤ 64),
    (F.pinned r₀).Supplied → (F.pinned r₀).FreeLevel x →
    Trajectory.Body.Safe β J A x → (-A,x,0) ∈ Plate β J A →
    Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
    d.Pulses → d.good = d.room.self_of_nhds.safe (F.grid.firstFace (-Critical.Budget.a*A)) →
    DriftWork d K D c hr hg hq

theorem CareSchedule.drift {K : ℝ} {D : ℕ} (a : CareSchedule W φ ψ m B J R C K τ M D c) :
    Schedule W φ ψ m .drift B J R C K τ M 0 0 := by
  filter_upwards [a] with A ha F r x d g hg hq hs hf hx hw hv hp hgood
  have ht := ha d g hg hq hs hf hx hw hv hp hgood
  intro a b Y hcen hinn v X j hj H hvel
  exact fun hX => (ht a b Y hcen hinn v j hj hvel hX).1

end ShapeGauges
end Critical.Shield.Method.Vary
end
