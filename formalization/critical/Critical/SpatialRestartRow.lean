import Critical.SpatialRestartCell

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartRowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartRowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)

def cubeProbe (hk : k ≤ endIndex) (x : UnitTorus) : Op →L[ℝ] ℝ :=
  (s.scheduled d.fit d.small hk).cellQuantityCLM (h₀) (d.fit.pos hk)
    (show (d.site hk).S ≤ 1 from under ((d.radius_upper hk).trans (by linarith only [s.pos])))
    (M*Real.log N) x

/-- Linear response of the actual averaged block to one noise direction. -/
def shortLine (hk : k ≤ endIndex) (x : UnitTorus) (z : ℕ → Ω) : D₀ →L[ℝ] ℝ :=
  let p := s.scheduled d.fit d.small hk
  ((d.cubeProbe hk x).comp (p.rowEffect (h₀) z)).comp
    ((h₀).jointRate (π₀) (level s N θ k) z)

/-- The earlier motion is evaluated on the target layer. The full centering
operator is retained even on inputs discarded by the subsequent truncation. -/
def earlierSlice (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (z : ℕ → Ω) : ℝ :=
  let p := s.scheduled d.fit d.small hk
  d.cubeProbe hk x
    (p.blockRow (h₀) (r₀) X (d.U (hi.trans hk) X (level s N θ k)) z -
      ∫ b, p.blockRow (h₀) (r₀) X (d.U hk X (level s N θ k)) b ∂ν₀) /
    scaling w A (r₀) X

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem split_center (Q : Op →L[ℝ] ℝ) (R : Op →L[ℝ] Op)
    (U : D₀ →L[ℝ] Op) (T V : Op) (x y : D₀) {σ : ℝ} (hσ : 0 < σ) :
    Q (T + R (σ • U x) - V)/σ =
      Q (T + R (σ • U y) - V)/σ + ((Q.comp R).comp U) (x-y) := by
  simp only [map_sub,map_add,map_smul,ContinuousLinearMap.comp_apply,smul_eq_mul]
  field_simp
  ring

theorem row_difference (hk : k < endIndex) (hi : i ≤ k) (X : TangentV) (x : UnitTorus)
    (z : ℕ → Ω) :
    d.normalizedRow hk X x z = d.earlierSlice hk.le hi X x z + d.shortLine hk.le x z
      ((d.motion hk.le X).perturb.average volume z -
        (d.motion (hi.trans hk.le) X).perturb.average volume z) := by
  let p := s.scheduled d.fit d.small hk.le
  exact split_center (d.cubeProbe hk.le x) (p.rowEffect (h₀) z)
    ((h₀).jointRate (π₀) (level s N θ k) z) (p.forwardMap (h₀) (r₀) z X)
    (∫ b, p.blockRow (h₀) (r₀) X (d.U hk.le X (level s N θ k)) b ∂ν₀)
    ((d.motion hk.le X).perturb.average volume z)
    ((d.motion (hi.trans hk.le) X).perturb.average volume z)
    (Shot.factor_pos A (r₀) w.2.1.2.1 X)

theorem row_split (hk : k < endIndex) (hi : i ≤ k) (X : TangentV) :
    ∀ᵐ z ∂ν₀, ∀ x, d.normalizedRow hk X x z =
      d.earlierSlice hk.le hi X x z + ∫ t, ∑ e ∈ d.batch hk.le i,
        d.shortLine hk.le x z ((d.motion hk.le X).perturb.term t e z) := by
  filter_upwards [d.prefix_average hi hk.le X, d.term_integrable hk.le X] with z hz ht
  intro x
  let T := d.shortLine hk.le x z
  let F := (d.motion hk.le X).perturb
  have hu : Integrable (fun t => ∑ e ∈ d.batch hk.le i, F.term t e z) volume :=
    integrable_finset_sum _ (fun e h => ht e (Finset.mem_filter.mp h).1)
  rw [d.row_difference hk hi X x z,hz,← T.integral_comp_comm hu]
  simp only [map_sum,T,F]

end Board
end Gauge
end Critical.Shield.Method.Vary
