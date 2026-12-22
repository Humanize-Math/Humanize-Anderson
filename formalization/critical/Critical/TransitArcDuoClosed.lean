import Critical.TransitArcBackScalar
import Critical.TangentFlowPhysical

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


theorem left_zero {A : ℝ} {Y : ℝ → Channels Ω}
    (hc : ∀ l, ContinuousAt (fun u => d2 μ (Y u 0 l) (Y u l 0)) t)
    (hy : ∀ᶠ u in 𝓝[<] t, ZeroTest μ u (Y u) A) :
    ZeroTest μ t (Y t) A := by
  intro l
  have h₁ : ContinuousAt (fun u => radiusTime u *
      (damping (radiusTime u) l * ‖d2 μ (Y u 0 l) (Y u l 0)‖)) t := by
    refine ContinuousAt.mul ?_ (ContinuousAt.mul ?_ (hc l).norm) <;>
      unfold radiusTime <;> try unfold damping
    all_goals fun_prop
  have h₂ : ContinuousAt (fun u => A/(512*(1+Stay.traceMass)) * weight (radiusTime u) l) t := by
    unfold weight warmWeight radiusTime
    fun_prop
  exact le_of_tendsto_of_tendsto h₁.continuousWithinAt h₂.continuousWithinAt
    (hy.mono fun _ hu => hu l)

end Critical.Tangent.Cubic.Feed

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcDuoClosedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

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



local notation "I" => PAM4D.Grid 4
open Cubic.Feed (ZeroTest)

include hw in
theorem zero_limit (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hc : ∀ᶠ t in 𝓝[<] y, ZeroTest law₀ t (h.records s₀ X j t) A) :
    ZeroTest law₀ y (h.records s₀ X j y) A := by
  apply Cubic.Feed.left_zero _ hc
  intro l
  let v := forward s₀ x.2.1 X
  obtain ⟨_,Y,he,hu⟩ := (h.active hj hy).representative v.2.1
    (h.safe_meas hj) (h.finite_jet hw hj v)
  have heq : (fun t => Cubic.d2 law₀ (h.records s₀ X j t 0 l) (h.records s₀ X j t l 0)) =
      (fun t => Cubic.d2 law₀ (Y t 0 l) (Y t l 0)) :=
    funext fun t => (hu t 0 l).second (hu t l 0)
  rw [heq]
  exact ((he.rows 0 l).double (he.rows l 0)).derivative.continuousAt

end Room
end Gauge
end Critical.Shield.Method.Vary
