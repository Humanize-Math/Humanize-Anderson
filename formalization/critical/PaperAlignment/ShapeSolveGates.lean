import PaperAlignment.ShapeSolveInner
import Critical.TangentThermalSlotPrices

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance solveGatesOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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
local notation "endLevel" => F.grid.firstFace (-Critical.Budget.a*A)
local notation "scanScale" => normalization A (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))
local notation "μ₀" => Sensor.law (d₀) (j+1)

open Tangent.Even
local notation "v₀" => arcDirectionAt (rad 0) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w))))

open Board
variable {k : ℕ}

variable {i l : ℕ} {D γ : ℝ}
open Even.Pieces Room
local notation "cost₀" => m.cost (Gauge.grid (stage)) (⌊A⌋₊:ℝ) i
local notation "blend" => Critical.TwoLoop.Return.FinitePart.segment φ ψ (Subtype.val r₀) (Subtype.property r₀)
local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
open scoped ContinuousMap
local instance solveGatesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance solveGatesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Shot.Thermal Shot.Backheat
open scoped Classical
open Shot
local notation "Z₀" => (ℕ → Ω)
local notation "Dᵣ" => UnitTorusDomain
local notation "sizeᵢ" => A^3*(rad i)

variable {o n r : ℕ} {L : ℝ}
def GateVector (X : Bloc) (hi : i ≤ endIndex) (E : Set Z₀) (k : ℕ) (x : UnitTorus)
    (R L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ Y : Z₀ → UnitTorus → ℝ, Measurable (Function.uncurry Y) ∧
    (∀ z a, 0 ≤ Y z a) ∧ (∀ z, ∃ d : ℝ, ∀ a, Y z a ≤ d) ∧
    (∀ a, eLpNorm (fun z => Y z a) 16 ((ν₀).restrict E) ≤ ENNReal.ofReal L) ∧
    ∀ᵐ z ∂(ν₀).restrict E, ∀ a, dist a x ≤ R*(Real.sqrt ((stage).grid.t (k+1))) → (stageRoom).mask k z a ≠ 0 →
      ∀ u, dist u a ≤ (Real.sqrt ((stage).grid.t (k+1))) →
        ‖(stageRoom).vectorRate k z (arcDirectionAt (rad 0) w.2.1.2.1 X) (totalMotion board hi X k z) u‖ ≤ Y z u

def GateRates (X : Bloc) (hi : i ≤ endIndex) (E : Set Z₀) (l : ℕ) (x : UnitTorus)
    (o : ℕ) (L : ℝ) : Prop :=
  ∀ k ∈ Finset.Ico (indices i) l, GateVector board X hi E k x (gateWidth A o) L

def PastView (n r : ℕ) (X : Bloc) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, l ∈ Set.Icc (indices (j+1)) (indices (j+2)) → ∀ b, b ∈ (stage).grid.arc l →
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      ∀ p : Ends, ∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
        let hi' : i ≤ endIndex := hi.trans (by omega)
        let E := ((stageRoom).safe l \ board.outage n r) ∩ {z | board.absent hi' l b p z}
        GateRates board X hi' E l p.2 (4*(2*n*r+2)) (Real.exp (A/8000)*H)

end ShapeGauges
end Critical.Shield.Method.Vary
end
