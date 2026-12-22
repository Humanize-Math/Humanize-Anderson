import Critical.AnnulusFrozenRows
import Critical.AnnulusFrozenLinear
import Critical.AnnulusFrozenSubtract

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTransformRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local notation "D₀" => Directions (endLevel+1)

def sensorLine (hl : l < s.grid.k) (hp : RateProbes s K) (z : ℕ → Ω)
    (x : UnitTorus) : D₀ →L[ℝ] (Fin (m.probes (Real.sqrt t₀)).m → ℝ) :=
  ((h₀).frozenLinear hl hp z x).comp ((h₀).frozenNoise (coord (endLevel+1)) l z)

theorem sensor_value (hl : l < s.grid.k) (hp : RateProbes s K) (z : ℕ → Ω)
    (x : UnitTorus) (hk : k ≤ endIndex) (X : TangentV) :
    d.sensorLine hl hp z x ((d.motion hk X).perturb.average volume z) =
    (h₀).frozenVectorRate l z 0 (d.frozenMotion hk X l z) x := rfl

theorem recent_exact (hk : k ≤ endIndex) (X : TangentV) (i : ℕ)
    (hl : l < s.grid.k) (hp : RateProbes s K) :
    ∀ᵐ z ∂ν₀, ∀ x, d.frozenRecent hk X i l z x = scaling w A (r₀) X *
      ‖∫ t, ∑ p ∈ d.batch hk (pause s N θ k i),
        d.sensorLine hl hp z x ((d.motion hk X).perturb.term t p z)‖ := by
  let r := pause s N θ k i
  have hi := pause_le s N θ k i
  filter_upwards [d.prefix_average hi hk X, d.term_integrable hk X] with z hz ht
  intro x
  let T := d.sensorLine hl hp z x
  let F := (d.motion hk X).perturb
  have hu : Integrable (fun t => ∑ p ∈ d.batch hk r, F.term t p z) volume :=
    integrable_finset_sum _ (fun p h => ht p (Finset.mem_filter.mp h).1)
  have he : T ((d.motion hk X).perturb.average volume z -
      (d.motion (hi.trans hk) X).perturb.average volume z) =
      ∫ t, ∑ p ∈ d.batch hk r, T (F.term t p z) := by
    rw [hz, ← T.integral_comp_comm hu]
    simp only [map_sum]
  have hs : (h₀).frozenVectorRate l z 0 (d.frozenMotion hk X l z -
      d.frozenMotion (hi.trans hk) X l z) x =
      T ((d.motion hk X).perturb.average volume z -
        (d.motion (hi.trans hk) X).perturb.average volume z) := by
    unfold T sensorLine
    rw [ContinuousLinearMap.comp_apply, map_sub]
    rfl
  exact congrArg (fun y => (scaling w A (r₀) X)*‖y‖) (hs.trans he)

end Board
end Gauge
end Critical.Shield.Method.Vary
