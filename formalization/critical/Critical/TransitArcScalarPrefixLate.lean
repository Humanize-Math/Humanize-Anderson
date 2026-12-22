import Critical.TransitArcScalarScaledPath
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarCloseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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






open Cubic.Feed.Scalar (tailFactor)
variable {U z : ℝ}

def tailPrice (C U R : ℝ) :=
  max (tailFactor U + 8*(320*R) + 8*U*(12+2*U)) (2 + 8*(320*R) + 8*U*(1+4*C))

theorem tailPrice_nonneg (hC : 0 ≤ C) (hU : 0 ≤ U) (hR : 0 ≤ R) :
    0 ≤ tailPrice C U R :=
  le_trans (by positivity : 0 ≤ 2 + 8*(320*R) + 8*U*(1+4*C)) (le_max_right _ _)

include hw in
theorem PathProbes.prefix_and_late
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (w : ThirdWindows W φ m B J R f d₀ N)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (q₁ : g.Shot (endTime))
    (fr : g.FreeLevel x) (hg' : ‖x.2.1‖ ≤ 1) (hs : 0 < σ)
    (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (he : EvidenceLift W φ m B J R f d₀ N)
    (hc : BackLaw W φ m B f d₀ M)
    (hR : 0 ≤ R) (hN : 320*R ≤ H₀)
    (hC : 0 ≤ C) (hterm : g.TerminalControl x e (C*σ))
    (hU : 0 ≤ U) (hp : PairModes W φ m B J R N U)
    (hk : 1 ≤ K) (hcut : y = endTime-(3/5)*Real.log N) (q₀ : g.Shot y)
    (hfix : Meter.Trace.FixedWindow N)
    (ha : ‖kinetic x‖ ≤ Meter.radius) (hsmall : ‖kinetic x‖ ≤ H₀/N)
    (hfirst : z ≤ -(2*β)*M) (hz : z ≤ y-Real.log N)
    (hd : h.NearAxis e L (Tangent.Radii.radius N M θ 0) z N σ)
    (hi₀ : h.IntegratedPath e (Tangent.Radii.radius N M θ 0) y N (K*σ)) :
    h.VariableErrors e L (Tangent.Radii.radius N M θ 0) z N σ K ∧
    h.LateResponse e (Tangent.Radii.radius N M θ 0) N σ (K*tailPrice C U R) := by
  have hs₀ : σ ≤ K*σ := le_mul_of_one_le_left hs.le hk
  have hn₀ := zero_lt_one.trans p.positive
  have dd := d.mono hn₀ hs₀
  have hb₀ := hsp.trans (mul_le_mul_of_nonneg_left hs₀ (Real.exp_pos _).le)
  have ht := hterm.mono (mul_le_mul_of_nonneg_left hs₀ hC)
  have hbulk := h.late_bulk hw p hn hb hi hx w.wide (hs.trans_le hs₀) hU hp hcut q₀ hi₀
  have hl : h.LateResponse e (Tangent.Radii.radius N M θ 0) N (K*σ) (tailPrice C U R) :=
    dd.late_response hw w p hn hb hi hx q₁ fr hg' (hs.trans_le hs₀) hb₀ he₁ he hc
      hR hN hC ht hU hp hbulk (le_max_left _ _) (le_max_right _ _)
  exact ⟨hi₀.prefix_errors p q₀ w.wide hs (zero_lt_one.trans_le hk) he₁ hfix ha hsmall hfirst hz hd,
    hl.restore hs hk hn₀ (tailPrice_nonneg hC hU hR)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
