import Critical.TransitArcSourceMass
import Critical.ClockPhysicalMatrix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSourceViewInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


local notation "Input" => ℝ × State × State

theorem ordinary_observed (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) :
    Cubic.Feed.Z law₀ (h.records s₀ X j y) k = ↑(g.observedMean x j y k) := by
  have he {t : ℝ} (ht : 0 < t) (ha : t = M) :
      g.fixedCourse ht x = g.sample x := by
    subst t
    exact g.fixed_at_base x
  have hh := (h.law_at_face hj hy k).integral_eq
  rw [show g.fixedCourse h.pos ((-M,x,(0:State)) : Input).2.1 = g.sample x
    from he _ (neg_neg M)] at hh
  rw [h.ordinary_mean s₀ X hj hy,hh]
  rfl

theorem ordinary_contrast (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k : Grid 4) :
    ‖Cubic.Feed.Z law₀ (h.records s₀ X j y) k -
      Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ =
      |g.observedMean x j y k - g.observedMean x j y 0| := by
  rw [h.ordinary_observed s₀ X hj hy k,h.ordinary_observed s₀ X hj hy 0,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

end Room
end Gauge
end Critical.Shield.Method.Vary
