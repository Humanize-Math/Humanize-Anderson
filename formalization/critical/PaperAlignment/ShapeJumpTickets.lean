import PaperAlignment.ShapeJumpTrace

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTicketsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpTicketsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTicketsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual
local notation "law₁" => d.pointLaw k

def shapeOld (hk : k ≤ endIndex) (X : TangentV) {i : ℕ} (hi : i < (F₀.pinned rₛ).grid.k) :=
  d.shapeSandwich ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X hi

def shapeRecent (hk : k ≤ endIndex) (X : TangentV) (i l : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  ‖(h₀).frozenVectorRate l z 0
    (fedValue d hk X l z -
      fedValue d ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X l z) x‖

def shapeFrozenRows (hk : k ≤ endIndex) (X : TangentV) (l f n a : ℕ) (u H : ℝ)
    (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < (F₀.pinned rₛ).grid.k, A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1) →
    (F₀.pinned rₛ).grid.t (l+1) ≤ A^(f+2+2*(4*n))*(F₀.pinned rₛ).grid.t (i+1) →
    let b := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
    frozenAhead (F₀.pinned rₛ) i l a b u H 1 (law₁) E (d.shapeOld hk X hi) ∧
    frozenHistory (F₀.pinned rₛ) l a b u H (law₁) E (d.shapeRecent hk X i l)

theorem shapeTickets (hk : k ≤ endIndex) (hl : l < level (F₀.pinned rₛ) N θ k)
    (hr : d.shapeFrozenRows hk X l f n a u H E)
    (hc : ShapeGauges.Move.Full d X 128 H c) :
    (h₀).FrozenTickets (hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound) f n a
      u c H 1 (law₁) E (arcDirectionAt (r₀) w.2.1.2.1 X) (fun z => d.shapeState hk X z l) := by
  intro i hi ht ht'
  have hs := ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  let hπ := (pause_le (F₀.pinned rₛ) N θ k i).trans hk
  let hi' := (hi.trans hl).trans_le hs
  obtain ⟨he,hg⟩ := hr i hi hi' ht ht'
  refine ⟨d.shapeState hπ X, d.shapeEvolution hπ X hs hl.le (fun _ ha => pause_before ha),
    d.shapeCoarse hπ Measure.restrict_le_self (hl.le.trans hs) hc,?_,?_⟩
  · have hm := d.shapeStamped hπ X hi' (hi.trans hl).le
    refine ⟨_,hm.stronglyMeasurable_mk,hm.ae_eq_mk,?_⟩
    intro y
    obtain ⟨F,hF,hc',hp⟩ := he y
    refine ⟨F,hF,hc',?_⟩
    filter_upwards [hm.ae_eq_mk,hp] with z hz hz'
    intro hx
    unfold frozenEntry
    rw [← hz]
    exact hz' hx
  have heq : (h₀).frozenCurrent l 1 (fun z => d.shapeState hk X z l)
      (d.shapeState hπ X) = d.shapeRecent hk X i l := by
    funext z x
    simp only [Room.frozenCurrent,shapeRecent,shapeState,add_sub_add_left_eq_sub,one_mul]
  rw [heq]
  exact hg

end Board
end Gauge
end Critical.Shield.Method.Vary
end
