import Critical.AnnulusFrozenTrackCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenMissFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)



local instance annulusFrozenMissSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenMissBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem guard_closed (x : UnitTorus) (l : ℕ) (R : ℝ) :
    IsClosed {u : D₀ | ∀ b ≤ l, ∀ y, dist y x ≤ R → (h₀).bareSpot (π₀) b u y = 0} := by
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  let c := (h₀).channels b (Fin.last b)
  let T := c.lift.comp ((π₀) b)
  exact isClosed_eq ((continuous_eval_const y).comp
    (c.signal.subtypeL.continuous.comp T.continuous)) continuous_const

theorem missed_spots (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.GuardRadii hk i l D) (x : UnitTorus) {p : Links N A θ k}
    (hp : p ∈ d.batch hk i) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D x t p = 0 →
      ∀ b ≤ l, ∀ y, dist y x ≤ range₀ →
      (h₀).bareSpot (π₀) b ((d.motion hk X).perturb.term t p z) y = 0 := by
  letI : MeasurableSpace (D₀) := borel _
  letI : BorelSpace (D₀) := ⟨rfl⟩
  let V := (d.motion hk X).perturb
  let T (a : (ℕ → Ω) × UnitTorus) := V.term a.2 p a.1
  let U := {u : D₀ | ∀ b ≤ l, ∀ y, dist y x ≤ range₀ →
    (h₀).bareSpot (π₀) b u y = 0}
  have hh : Measurable T :=
    (Even.Pieces.measured_term W (d.motion hk X).measures
      ((d.pairs hk).stencil (endLevel)) p).measurable
  have hm : MeasurableSet {a : (ℕ → Ω) × UnitTorus |
      hits D x a.2 p = 0 → T a ∈ U} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((hits_meas D x p).comp measurable_snd)
      measurable_const).compl.union ((d.guard_closed x l (range₀)).measurableSet.preimage hh)
  refine (Measure.ae_ae_comm (p:=fun z t => hits D x t p = 0 → T (z,t) ∈ U) hm).mpr ?_
  filter_upwards with t
  by_cases he : hits D x t p = 0
  · exact (d.missed_shift hk X hg x t hp he).mono fun _ hz _ => hz
  · exact .of_forall fun _ h => (he h).elim

end Board
end Gauge
end Critical.Shield.Method.Vary
