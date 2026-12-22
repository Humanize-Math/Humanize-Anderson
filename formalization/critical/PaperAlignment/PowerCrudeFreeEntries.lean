import PaperAlignment.PowerCrudeFreeSource
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeEntriesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

/-- T:freecenter at the transport exponent 128, with any prescribed remainder
power. The tail and local restriction estimates refer to incoming entries,
using white-noise samples within the specified distance and level. -/
theorem T_onemotion_free_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      (∀ᶠ A in atTop, Nonempty (Gauge W φ m B A)) ∧
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∀ L C c : ℝ, 0 ≤ C → 0 < c → ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {x : State} {s : Gauge W φ m B A},
      N ≤ A → A ≤ 2*N → Trajectory.Body.Safe β J A x →
      Through (s.rolling A x) P (-A/100) (2*R) →
      ∃ d : Board s (-A,x,0) N θ M,
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {X : TangentV} {H E K₁ : ℝ},
        ‖X‖ ≤ E → Real.exp (-N)*E ≤ H → 2 ≤ K₁ →
        d.RawIncoming hj X C c K₁ H E →
        ∀ z, Bound ν₀ 128 (d.freeCentered hj X z)
          (3*d.propagationCost X j x.2.1 + N^(-L)*H) := by
  filter_upwards [T_onemotion_free_power W φ] with β h
  filter_upwards [h] with B h
  obtain ⟨q,m,hw,h⟩ := h
  refine ⟨q,m,hw,?_⟩
  filter_upwards [h] with R h
  filter_upwards [h] with J h
  intro θ hθ ht L C c hC hc
  filter_upwards [h θ hθ ht L C c hC hc] with M h
  filter_upwards [h] with N h
  intro A x s ha ha' hx hS
  obtain ⟨d,hgood,hg⟩ := h (s:=s) ha ha' hx hS
  refine ⟨d,hgood,?_⟩
  intro j hj X H E K₁ hX hH hK hlocal
  have hh : 0 ≤ H := (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans hX)).trans hH
  exact hg hj hX hH hK (d.incoming_of_raw hj hC hc hh hlocal)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
