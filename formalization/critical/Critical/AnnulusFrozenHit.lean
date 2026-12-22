import Critical.AnnulusFrozenSchedule
import Critical.AnnulusFrozenTransformRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenHitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {lo D : ℕ}

def hits (D : ℕ) (x t : UnitTorus) (p : Links N A θ k) : ℝ :=
  if dist x (place p.1 t) < A^D/lattice N A θ k p.1.1.1 then 1 else 0

theorem hits_meas (D : ℕ) (x : UnitTorus) (p : Links N A θ k) :
    Measurable (fun t => hits D x t p) :=
  Measurable.ite (measurableSet_lt
    (measurable_const.dist (place_measured p.1)) measurable_const)
    measurable_const measurable_const

theorem hits_size (D : ℕ) (x t : UnitTorus) (p : Links N A θ k) :
    ‖hits D x t p‖ ≤ 1 := by
  unfold hits
  split <;> simp

def hitSum (hk : k ≤ endIndex) (X : TangentV) (i D : ℕ)
    (x : UnitTorus) (z : ℕ → Ω) :=
  ∫ t, ∑ p ∈ d.batch hk i, hits D x t p * ‖(d.motion hk X).perturb.term t p z‖

def hit_list (hk : k ≤ endIndex) (X : TangentV)
    (hi : lo ≤ i) (D : ℕ) (x : UnitTorus) :
    d.WindowList hk X lo D (d.hitSum hk X i D x) where
  S := d.batch hk i
  hs := Finset.filter_subset _ _
  after _ hp := hi.trans (Finset.mem_filter.mp hp).2
  L := hits D x
  measured := hits_meas D x
  size t p _ := hits_size D x t p
  x := x
  near t p _ h := by
    unfold hits at h
    exact of_not_not fun hb => h (if_neg hb)
  value := rfl

theorem hits_integrable (hk : k ≤ endIndex) (X : TangentV) (D : ℕ) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ i, Integrable (fun t => ∑ p ∈ d.batch hk i,
      hits D x t p * ‖(d.motion hk X).perturb.term t p z‖) volume := by
  filter_upwards [d.term_integrable hk X] with z hz
  intro i
  refine integrable_finset_sum _ (fun p h => ?_)
  have hu := hz p (Finset.mem_filter.mp h).1
  exact hu.norm.bdd_mul (hits_meas D x p).aestronglyMeasurable
    ⟨1,fun t => hits_size D x t p⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
