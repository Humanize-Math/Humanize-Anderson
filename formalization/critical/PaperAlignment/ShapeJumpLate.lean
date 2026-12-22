import PaperAlignment.ShapeJumpTickets
import PaperAlignment.ShapeJumpDiscount
import PaperAlignment.ShapeJumpWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpLateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpLateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpLateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shapeTouch (hl : l < (F₀.pinned rₛ).grid.k) :
    (h₀).touch l = (h₀).frozen_touch l := by
  have he : (h₀).mask l = (h₀).frozenMask l := funext ((h₀).mask_sensor hl)
  have hc : (h₀).alarmCell l = (h₀).frozenCell l := by
    funext a
    rw [(h₀).alarmCell_eq,(h₀).frozenCell_eq,he]
  unfold touch frozen_touch
  rw [hc]

theorem shapeFromFrozen (hj : j < endIndex) (hl : l < (F₀.pinned rₛ).grid.k)
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+11)*A)))
    (h : Guard (d.pointLaw (j+1)) (fun x => (h₀).frozen_touch l x \ E)
      (fun z x => (1:ℝ)*‖(h₀).frozenVectorRate l z (arcDirectionAt (r₀) w.2.1.2.1 X)
        (d.shapeState hj X z l) x‖) ((A^32)⁻¹*H)) :
    d.shapePrice hj X l H c := by
  refine ⟨E,hE,he,?_⟩
  have hh : d.shapeSlope hj X l =
      (fun z x => (1:ℝ)*‖(h₀).frozenVectorRate l z (arcDirectionAt (r₀) w.2.1.2.1 X)
        (d.shapeState hj X z l) x‖) := by
    funext z x
    rw [shapeSlope,(h₀).vectorRate_sensor hl,one_mul]
    rfl
  rw [d.shapeTouch hl,hh]
  exact h

theorem shapeLate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {χ : ℝ} (hχ : 0 < χ) (a n : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {θ M : ℝ} {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1} {w : Input}
    (d : Board (F.pinned r) w A θ M) {j l : ℕ} (hj : j < Tangent.Radii.count A A θ)
    {η b ε D κ K C H u c : ℝ} {o : ℕ} {X : TangentV} {E : Set (ℕ → Ω)},
    l ∈ between (F.pinned r) A θ j → ShapeGauges.Move.Full d X 128 H c →
    A^(f+2+2*(4*n))*F.grid.t 0 ≤ F.grid.t (l+1) → 0 ≤ ε → 0 ≤ b → c+26 ≤ η →
    FrozenWindow (F.pinned r) (f+2+2*(4*n)) n b K η C ε D κ o →
    d.FrozenSurvey (j+1) f n u χ c E →
    d.shapeFrozenRows hj X l f n (a+Even.offsetDegree χ A) u H E → d.shapePrice hj X l H c := by
  filter_upwards [shapeFlexible W φ ψ m B hχ a n hf,shapeBuffer (W:=W) (B:=B) m φ ψ hχ]
    with A hL hi θ M F r w d j l hj η b ε D κ K C H u c o X E hl hco ht hε hb hη hz hs hr
  let V := forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
  have hH := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hco.1) (Real.exp_pos _)
  have hc' : (1:ℝ)*‖kinetic (arcDirectionAt (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X).2.1‖ ≤
      Real.exp (c*A)*H := by
    rw [one_mul]
    exact (norm_snd_le V.2.1.2).trans
      ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans hco.1)))
  have hk := ((F.pinned r).scheduled d.fit d.small hj).bound
  have hl' := (Finset.mem_Ico.mp hl).2
  letI : IsFiniteMeasure (d.pointLaw (j+1)) := by unfold pointLaw; infer_instance
  exact d.shapeFromFrozen hj (d.between_lt hj hl) hs.measurable hs.tail
    (hL r d.room.self_of_nhds hl' hk Measure.restrict_le_self zero_lt_one hH hc' ht hε hb hη hz
      hs.measurable (.of_forall hs.compact) hs.cells (hi r d hj hl) (d.shapeTickets hj hl' hr hco))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
