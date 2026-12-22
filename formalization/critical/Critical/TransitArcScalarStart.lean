import Critical.TransitArcScalarWindows
import Critical.TransitArcScalarSolve
import Critical.TangentDuoPilotBase
import Critical.TangentDuoSuffixSeal
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "a₀" => Readout.reference h.data
local notation "H₀" => Tangent.Origin.root N
open Cubic.Feed (Wide meanSize tangentSize pairSize)

open Cubic.Warm
open Cubic.Feed (duoScale Low)
open LinearFlow.Meter (metricSymbol)

attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}



open Cubic.Feed (endPrice traceBudget)

def scalarFactor (C R U : ℝ) : ℝ := max 1 (endPrice (traceBudget C R U) 2)

def responsePrice (C R U : ℝ) : ℝ := scalarFactor C R U * tailPrice C U R

theorem scalarFactor_large (C R U : ℝ) : 1 ≤ scalarFactor C R U := le_max_left _ _

theorem responsePrice_nonneg (hC : 0 ≤ C) (hR : 0 ≤ R) (hU : 0 ≤ U) :
    0 ≤ responsePrice C R U :=
  mul_nonneg (zero_le_one.trans (scalarFactor_large _ _ _)) (tailPrice_nonneg hC hU hR)

def ScalarStart (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J N : ℝ) : Prop :=
  ∀ {M θ R u : ℝ} {g : Gauge W φ m B M}
    {b : ℝ → State} {r σ l : ℝ} {L : Coordinates.Kinetic}
    (_p : Fit N M θ),
    MeanPath.Interior (g.sample (b r)) P R u → Trajectory.Body.Safe β J M (b r) →
    ∀ fr : g.FreeLevel (b r), 0 < σ → ‖L‖ ≤ 1 →
    |σ⁻¹*l| ≤ 800/Real.sqrt N → cellMassSpeed M N J σ b r →
    ∀ K : ℝ, 1 ≤ K →
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let X := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
    let V := h.records t X (g.grid.firstFace (Real.log t)) (Real.log t)
    Cubic.Feed.Scalar.Tilt.Initial law₀ V N (K*σ) (radiusTime (Real.log t))

theorem scalar_start_windows
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (B J : ℝ) (hβ : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ScalarStart W φ m B J N := by
  filter_upwards [PathProbes.initial_d₂ W φ m b.profiles B J hβ] with N h
  intro M θ R u g b r σ l L p hi hx fr hs hL hl hm K hk
  apply Cubic.Feed.Scalar.Tilt.Initial.of_legs
  intro i j k l'
  exact (h p hi hx fr hs hL hl hm i j k l').trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hs.le hk) (by positivity))

theorem TraceBound.increase (d : h.TraceBound e A N σ K) (hs : 0 ≤ σ) (hK : K ≤ U) :
    h.TraceBound e A N σ U := by
  intro n hn t ht hu
  exact (d n hn t ht hu).trans (mul_le_mul_of_nonneg_right hK hs)

end Room
end Gauge
end Critical.Shield.Method.Vary
