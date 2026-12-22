import Critical.AnnulusFrozenStamp
import Critical.TransitFrozenCoarse
import Critical.AnnulusFrozenEnvelope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def frozenOld (hk : k ≤ endIndex) (X : TangentV) {i : ℕ} (hi : i < s.grid.k) (z : ℕ → Ω) :=
  Shot.sandwich ((h₀).frozenFace hi) z (passing w A (r₀) X).2.1
    (d.frozenState ((pause_le s N θ k i).trans hk) X z i)

def frozenRecent (hk : k ≤ endIndex) (X : TangentV) (i l : ℕ) (z : ℕ → Ω) (x : UnitTorus) :=
  scaling w A (r₀) X * ‖(h₀).frozenVectorRate l z 0
    (d.frozenMotion hk X l z -
      d.frozenMotion ((pause_le s N θ k i).trans hk) X l z) x‖

/-- Two localized estimates suffice. The earlier heat test is measured on
the actual screened operator, and the recent increment only contains the
additional directions that have entered since the earlier time. -/
def FrozenRows (hk : k ≤ endIndex) (X : TangentV) (l f n a : ℕ) (u H : ℝ)
    (E : Set (ℕ → Ω)) :=
  ∀ i, i < l → ∀ hi : i < s.grid.k, A^f*s.grid.t (i+1) ≤ s.grid.t (l+1) →
    s.grid.t (l+1) ≤ A^(f+2+2*(4*n))*s.grid.t (i+1) →
    let b := Board.order (f+2+2*(4*n)) (((f+2+2*(4*n))+2)*(6*n+7))
    let σ := scaling w A (r₀) X
    frozenAhead s i l a b u H σ (μ₀) E (d.frozenOld hk X hi) ∧
    frozenHistory s l a b u H (μ₀) E (d.frozenRecent hk X i l)

theorem frozen_tickets (hk : k ≤ endIndex) (hl : l < level s N θ k)
    (hr : d.FrozenRows hk X l f n a u H E)
    (hc : ∀ i, FrozenCoarse (P:=P) i l (μ₀)
      (d.frozenState ((pause_le s N θ k i).trans hk) X) (σ₀) (E₀)) :
    (h₀).FrozenTickets (hl.trans_le (s.scheduled d.fit d.small hk).bound) f n a
      u c H (σ₀) (μ₀) E (v₀) (fun z => d.frozenState hk X z l) := by
  intro i hi ht ht'
  have hs := (s.scheduled d.fit d.small hk).bound
  let hπ := (pause_le s N θ k i).trans hk
  let hi' := (hi.trans hl).trans_le hs
  obtain ⟨he,hg⟩ := hr i hi hi' ht ht'
  refine ⟨d.frozenState hπ X, d.frozen_evolution hπ X (by linarith only [s.large])
    hs hl.le (fun _ ha => pause_before ha),hc i,?_,?_⟩
  · exact (d.motion hπ X).frozen_stamped d.room (v₀) hi' (hi.trans hl).le he
  have heq : (h₀).frozenCurrent l (σ₀) (fun z => d.frozenState hk X z l)
      (d.frozenState hπ X) = d.frozenRecent hk X i l := by
    funext z x
    simp only [Room.frozenCurrent,frozenRecent,frozenState,add_sub_add_left_eq_sub]
  rw [heq]
  exact hg

end Board
end Gauge
end Critical.Shield.Method.Vary
