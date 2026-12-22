import Critical.AnnulusBallDrift
import Critical.AnnulusHeatUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallPauseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

variable {i l : ℕ}

def pause (s : Gauge W φ m B A) (N θ : ℝ) (k i : ℕ) :=
  Nat.find (show ∃ r, r = k ∨ (r < k ∧ i < level s N θ r) from
    ⟨k,Or.inl rfl⟩)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pause_ends (s : Gauge W φ m B A) (N θ : ℝ) (k i : ℕ) :
    pause s N θ k i = k ∨ (pause s N θ k i < k ∧ i < level s N θ (pause s N θ k i)) :=
  Nat.find_spec (show ∃ r, r = k ∨ (r < k ∧ i < level s N θ r) from
    ⟨k,Or.inl rfl⟩)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pause_le (s : Gauge W φ m B A) (N θ : ℝ) (k i : ℕ) :
    pause s N θ k i ≤ k :=
  (pause_ends s N θ k i).elim Eq.le fun h => h.1.le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pause_before (h : j < pause s N θ k i) : level s N θ j ≤ i := by
  by_contra! h'
  exact Nat.find_min _ h (.inr ⟨h.trans_le (pause_le s N θ k i),h'⟩)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pause_after (hk : k ≤ endIndex) (hr : Regime C N θ)
    (hj : pause s N θ k i ≤ j) (hj' : j < k) : i < level s N θ j := by
  rcases pause_ends s N θ k i with he|he
  · exact (not_le.mpr hj' (he.ge.trans hj)).elim
  exact he.2.trans_le (d.level_le (hj'.le.trans hk) hj hr)

def beforeFace (hk : k ≤ endIndex) (X : TangentV) (i : ℕ) :=
  d.state ((pause_le s N θ k i).trans hk) X

def complete (X : TangentV) :=
  ∀ {r} (hr : r ≤ endIndex), WindowResponse (h₀) (d.motion hr X).response (d.motion hr X).off

theorem complete_eventually (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {N θ M : ℝ}
      (d : Board s w N θ M), d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 →
      ∀ X : TangentV, d.complete X := by
  filter_upwards [Room.RawMotion.window_response W φ m B] with A he
  intro s w N θ M d hh X r hr
  exact he _ d.room hh (d.motion hr X)

theorem rolled (hk : k ≤ endIndex) (ho : d.complete X) (hl : l ≤ level s N θ k) (i : ℕ) :
    ∀ᵐ z ∂d.pointLaw k,
      (h₀).Follows z (passing w A (r₀) X) (d.beforeFace hk X i z) i l := by
  refine ae_mono (Measure.restrict_mono (Shot.later_safe (h₀) hl) le_rfl) ?_
  apply Shot.Propagates.along
  apply (ho ((pause_le s N θ k i).trans hk)).carry
    (hl.trans (s.scheduled d.fit d.small hk).bound)
  intro r hr
  rw [d.motion_off]
  exact fun a ha => Nat.lt_succ.mpr ((pause_before ha).trans (Finset.mem_Ico.mp hr).1)

end Board
end Gauge
end Critical.Shield.Method.Vary

