import Critical.TransitArcScalarControl
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual

variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M

variable {U : ℝ} {hb : β ≤ 1/100000000}



open Cubic.Feed (endPrice traceBudget)

theorem ScalarWindow.responses (w : ScalarWindow W φ m B J R f d₀ C N M hb)
    (hstart : ScalarStart W φ m B J N)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hkin : ‖kinetic (b r)‖ ≤ Meter.radius) (hsmall : ‖kinetic (b r)‖ ≤ H₀/N)
    (hz : AllModes W φ m B J R N) (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (ht : fr.around.self_of_nhds.TraceBound (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ (endPrice (traceBudget C R U) 2)) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let e := arcDirection b r l (σ • L)
    h.RotatingRemainders e L t (-(2*β)*M) N σ (scalarFactor C R U) 106 ∧
    h.LateResponse e t N σ (responsePrice C R U) := by
  have hk := scalarFactor_large C R U
  have hy : -M/100 ≤ -(2*β)*M := by
    linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos]
  have q₀ : g.Shot (-(2*β)*M) := g.strip_shot (by linarith only [hy,g.pos])
    (by linarith only [mul_pos q.beta g.pos])
  exact w.solve p hi hx fr hs hL hl hm hterm hkin hsmall hz hU hp hk q₀ le_rfl hy d
    (hstart p hi hx fr hs hL hl hm _ hk) (ht.increase hs.le (le_max_right _ _))


def endCharge (C R U : ℝ) : ℝ := max (traceBudget C R U) (responsePrice C R U)

theorem endCharge_nonneg (hC : 0 ≤ C) (hR : 0 ≤ R) (hU : 0 ≤ U) :
    0 ≤ endCharge C R U :=
  (responsePrice_nonneg hC hR hU).trans (le_max_right _ _)

theorem ScalarControl.read (w : ScalarControl W φ m B J R f d₀ C U N M hb)
    (p : Fit N M θ) (hi : MeanPath.Interior (g.sample (b r)) P R u)
    (hx : Trajectory.Body.Safe β J M (b r)) (fr : g.FreeLevel (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hl : |σ⁻¹*l| ≤ 800/Real.sqrt N)
    (hm : cellMassSpeed M N J σ b r)
    (hterm : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (C*σ))
    (hsmall : ‖kinetic (b r)‖ ≤ H₀/N)
    (d : fr.around.self_of_nhds.PathProbes (arcDirection b r l (σ • L))
      (Tangent.Radii.radius N M θ 0) N σ f d₀) :
    let h := fr.around.self_of_nhds
    let t := Tangent.Radii.radius N M θ 0
    let e := arcDirection b r l (σ • L)
    h.TraceBound e t N σ (scalarFactor C R U) ∧
    h.RotatingRemainders e L t (-(2*β)*M) N σ (scalarFactor C R U) 106 ∧
    h.EndRates e t N σ (endCharge C R U) := by
  obtain ⟨hrate,ht⟩ := w.window.rates p hi hx fr hs hL hl hm hterm
    w.whole w.angle w.positive w.pairs w.disc w.spacing d
  obtain ⟨he,hz⟩ := w.window.responses w.start p hi hx fr hs hL hl hm hterm (w.small hx)
    hsmall w.modes w.positive w.pairs d ht
  have hk := Cubic.Feed.traceBudget_nonneg w.window.cost w.window.nonnegative w.positive
  refine ⟨ht.increase hs.le (le_max_right _ _),he,
    hrate.combine hk (le_max_left _ _) p hb w.window.regular hs.le ?_⟩
  intro j hj y hy hyt
  refine (hz j hj y hy hyt).trans ?_
  unfold Cubic.Feed.endSlope
  have hn := zero_lt_one.trans p.positive
  have hc : responsePrice C R U ≤ endCharge C R U := le_max_right _ _
  gcongr

end Room
end Gauge
end Critical.Shield.Method.Vary
