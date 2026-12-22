import Critical.SpatialRestartTiltReflect
import Critical.SpatialRestartTiltReflection
import Critical.TransitArcScalarStage


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tiltPhysicalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual


variable {h} {e : State}
local notation "endTime" => -β*M


open Cubic.Ordered (Jumps Tiny basic marked Improved)



open Cubic.Feed.Scalar
open scoped ComplexConjugate FixedMass InnerProductSpace


omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem tilt_flip (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    Tilt.Flipped law₀ (h.records s₀ X j y) :=
  LoopReflection.real_slot h hw hj hy s₀ X

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem tilt_path_rate (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    Tilt.PathRate law₀ (h.records s₀ X j) (Readout.reference h.data) y := by
  refine ⟨(h.tilt_flip hw s₀ X hj hy).diag _ _ (LoopReflection.even_matrix h.data.G),?_⟩
  intro i j k l hi
  exact Tilt.flow (h.active hj hy) (h.safe_meas hj) (h.finite_jet hw hj (forward s₀ x.2.1 X))
    (h.records_balanced hm s₀ X hj hy) hi

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem tilt_actual (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) :
    let V := h.records s₀ X j y
    (∀ᵐ z ∂law₀, conj ((V 0 0).value z) = (V 0 0).value z) ∧
    (∀ᵐ z ∂law₀, conj ((V 0 0).tangent z) = (V 0 0).tangent z) := by
  intro V
  constructor
  · have hs := (h.contact hj hy).field_symmetric
    refine .of_forall fun z => ?_
    have he := (h.contact hj hy).arc_field z
    rw [show -(h.contact hj hy).s = y from neg_neg _] at he
    change conj ⟪torusOperatorMode 1 (0:Grid 4),
      arcPotential (h.contact hj hy).a (h.contact hj hy).b y z (torusOperatorMode 1 (0:Grid 4))⟫_ℂ = _
    rw [he,inner_conj_symm,hs z,← he]
    rfl
  have hs := (ae_restrict_iff' (h.safe_meas hj)).mp
    (h.tangent_symm hw hj (forward s₀ x.2.1 X))
  filter_upwards [hs] with z hz
  change conj (Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) 0 0) =
    Cubic.marked _ _ _ (Cubic.tested _ _ _ _ _ _ z) 0 0
  rw [Cubic.marked,Cubic.tested]
  by_cases he : z ∈ h.safe j
  · simp only [Set.indicator_of_mem he]
    rw [inner_conj_symm,Cubic.drive,inner_neg_right,inner_neg_left,
      inner_add_left,inner_add_right,hz he,Cubic.gradient_symmetric]
  simp [Set.indicator_of_not_mem he]

end Room
end Gauge
end Critical.Shield.Method.Vary

