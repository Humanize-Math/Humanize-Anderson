import Critical.TransitArcSourceView
import Critical.TransitArcLoopFace
import Critical.TransitArcLoopSample
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance loopPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open TwoLoop.Physical.Character
open Outer.Residual

private theorem ident_pair {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} {X Y : Ω₁ → ℂ} {U V : Ω₂ → ℂ}
    (hi : IdentDistrib (fun z => (X z,Y z)) (fun z => (U z,V z)) μ ν) :
    Cubic.pair μ X Y = Cubic.pair ν U V := by
  have he : Measurable (fun z : ℂ × ℂ => z.1*z.2) := measurable_fst.mul measurable_snd
  exact congrArg₂ (· - ·) (hi.comp he).integral_eq
    (congrArg₂ (· * ·) (hi.comp measurable_fst).integral_eq (hi.comp measurable_snd).integral_eq)

theorem ordinary_pair (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k l : Grid 4) :
    Cubic.Feed.plain law₀ (h.records s₀ X j y) k l =
      rawPair (supply P) (courseField (g.sample x) j y) k l := by
  have he {t : ℝ} (ht : 0 < t) (ha : t = M) :
      g.fixedCourse ht x = g.sample x := by
    subst t
    exact g.fixed_at_base x
  have hh := h.loop_at_face hj hy k l
  rw [show g.fixedCourse h.pos ((-M,x,(0:State)) : Input).2.1 = g.sample x
    from he _ (neg_neg M)] at hh
  let c := h.contact hj hy
  have ha : arcPotential c.a c.b y = c.field := by
    funext z
    have hu := c.arc_field z
    rw [show -c.s = y from neg_neg _] at hu
    exact hu
  change rawPair law₀ (arcPotential c.a c.b y) k l = _
  rw [ha]
  exact ident_pair hh

theorem ordinary_angle (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (k l : Grid 4) :
    Cubic.Feed.reflectedPlain law₀ (h.records s₀ X j y) k l =
      rawAngle (supply P) (courseField (g.sample x) j y) k l := by
  rw [Cubic.Feed.reflectedPlain,show Cubic.Feed.C law₀ (h.records s₀ X j y) l =
    Cubic.Feed.plain law₀ (h.records s₀ X j y) 0 l from rfl,rawAngle,
    h.ordinary_pair s₀ X hj hy,h.ordinary_pair s₀ X hj hy,h.ordinary_pair s₀ X hj hy]

end Room
end Gauge
end Critical.Shield.Method.Vary
