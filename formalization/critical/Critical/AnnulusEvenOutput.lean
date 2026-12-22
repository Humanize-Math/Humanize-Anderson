import Critical.AnnulusEvenKinetic


noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}


theorem Capped.affine [IsProbabilityMeasure μ] {D : ℝ} (h : Capped μ p f B)
    (hp : p ≠ 0) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hu : ∀ᵐ z ∂μ, ‖g z‖ ≤ D*(C+‖f z‖)) : Capped μ p g (D*(C+B)) := by
  obtain ⟨Y,hY,he⟩ := h
  have ha := ((Bound.constant (le_of_eq (Real.norm_of_nonneg hc))).add hY hp).scale D
  rw [Real.norm_of_nonneg hd] at ha
  exact ⟨_,ha,(hu.and he).mono fun _ hz =>
    hz.1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz.2) hd)⟩

end Critical.Tangent.Even

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointOutputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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



def kineticCost (s : Gauge W φ m B A) := 8*(β+q.setup.potential/s.startTime+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem kineticCost_nn (s : Gauge W φ m B A) : 0 ≤ kineticCost s := by
  have hp := q.beta
  have hh := s.startTime_pos
  have h₁ := q.setup.bound
  unfold kineticCost
  positivity

theorem current_128 (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) {D E : ℝ}
    (ht : Even.Capped ν₀ 128 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) D)
    (hu : Even.Capped ν₀ 128 (d.U hk X (level s N θ j)) E) :
    Even.Capped ν₀ 128 (d.current hj hk X)
      ((4/β^2 / (d.site hj).S)*(kineticCost s*‖forward (r₀) w.2.1.2.1 X‖+(D+E))) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := s.scheduled d.fit d.small hj
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have hp := (d.site hj).positive
  refine (ht.sub hu (by decide)).affine (by decide)
    (mul_nonneg (kineticCost_nn s) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  rw [d.current_eq hj hk X z]
  refine (Reading.sandwich_budget (d.site hj) z hs
    ((h₀).bounded p.bound (restore W z)) v.2.1 (d.force hj hk X z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn s)) le_rfl) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
