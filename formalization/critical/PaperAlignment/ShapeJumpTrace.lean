import PaperAlignment.ShapeJumpGuard
import Critical.MeterSensorSignals
import Critical.AnnulusFrozenRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpTraceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTraceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual

def shapeState (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (r : ℕ) :=
  inputJet (h₀) (r₀) X r z + fedValue d hk X r z

theorem shapeEvolution (hk : k ≤ endIndex) (X : TangentV)
    (hj : j ≤ (F₀.pinned rₛ).grid.k) (hl : l ≤ j)
    (hi : ∀ a < k, level (F₀.pinned rₛ) N θ a ≤ i) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe j), (h₀).FrozenFollows z
      (arcDirectionAt (r₀) w.2.1.2.1 X) (d.shapeState hk X z) i l := by
  let V := shapeMotion d hk X
  have ha := d.fit.positive.le.trans d.fit.low
  have hu : Shot.Propagates (h₀) 0 V.response i l := by
    refine (h₀).propagates _ _ _ _ d.room (hl.trans hj) ?_
    intro r hr
    apply V.silent ha
    intro b _
    exact Nat.lt_succ.mpr ((hi _ b.1.1.1.isLt).trans (Finset.mem_Ico.mp hr).1)
  let v := arcDirectionAt (r₀) w.2.1.2.1 X
  have ht := (h₀).shape_follows (hl.trans hj) hu v
    ((h₀).shapeJet φ ψ v X.1) (normalization A (r₀) w.2.1.2.1 X)
  filter_upwards [ae_mono (Measure.restrict_mono (Shot.later_safe (h₀) hl) le_rfl) ht] with z hz
  intro r hr
  rw [← (h₀).rate_sensor ((Finset.mem_Ico.mp hr).2.trans_le (hl.trans hj))]
  exact hz r hr

theorem shapeCoarse (hk : k ≤ endIndex) {μ : Measure (ℕ → Ω)} (hμ : μ ≤ ν₀)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) (hf : ShapeGauges.Move.Full d X 128 H c) :
    FrozenCoarse (P:=P) i l μ (d.shapeState hk X) 1 (E₀) := by
  intro r hr
  have ht := (Finset.mem_Icc.mp hr).2.trans hl
  obtain ⟨Y,hY,hy⟩ := (hf.2.1 r ht).add (hf.2.2 hk r ht) (by decide)
  refine ⟨Y,hY,?_⟩
  filter_upwards [ae_mono hμ hy] with z hz
  rw [one_mul]
  exact hz

def shapeSandwich (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k) (z : ℕ → Ω) :=
  Shot.sandwich ((h₀).frozenFace hi) z (arcDirectionAt (r₀) w.2.1.2.1 X).2.1 (d.shapeState hk X z i)

open Shot Room.RawMotion in
theorem shapeStamped (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < (F₀.pinned rₛ).grid.k) (hj : i ≤ j) :
    AEStronglyMeasurable (d.shapeSandwich hk X hi)
      ((ν₀).restrict ((h₀).safe j)) := by
  let a := (h₀).frozenFace hi
  let v := arcDirectionAt (r₀) w.2.1.2.1 X
  have hb : StronglyMeasurable a.b.V := (h₀).frozenV_meas i
  have hg := green_meas a hb
  have hv := insertion_meas a hb v.2.1
  have hm := (finite_inputJet (h₀) d.room hi.le (r₀) X).1
  have hu := (responseValue_mem d hk X (motionRows d X k) hi.le).1
  have ht : AEStronglyMeasurable (fun z => d.shapeState hk X z i)
      ((ν₀).restrict ((h₀).safe j)) :=
    (hm.add hu).mono_measure (Measure.restrict_mono (Shot.later_safe (h₀) hj) le_rfl)
  exact (hg.aestronglyMeasurable.mul
    (hv.aestronglyMeasurable.add (ht.mul hg.aestronglyMeasurable))).const_smul ((-(a.base^2)⁻¹:ℝ):ℂ)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
