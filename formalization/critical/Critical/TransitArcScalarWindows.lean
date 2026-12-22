import Critical.TransitArcScalarWindow
import Critical.SpatialRestartMeanFinal
import Critical.SpatialRestartTiltWindows
import Critical.SpatialRestartTiltMassCorner
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVariableWindowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



private theorem scalar_spacing (h : Cubic.Feed.Early (β/4) M) (hn : 0 < N) (hm : N ≤ M) :
    2*Real.log N ≤ β*M ∧ N ≤ Real.exp (β/2*M) := by
  have he := (h.small (-(β/4)*M) le_rfl).trans (one_div_le_one_div_of_le hn hm)
  rw [radiusTime,← Real.exp_nat_mul] at he
  have hl := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp,one_div,Real.log_inv] at hl
  push_cast at hl
  refine ⟨by linarith only [hl],?_⟩
  exact (Real.log_le_iff_le_exp hn).mp (by linarith only [hl])

theorem scalar_windows
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (b : Family m) (hB : 0 < B) (hT : TalentiSharpSobolev4)
    (hβ : β ≤ 1/100000000) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ J in atTop, ∀ C ≥ (0:ℝ), ∀ f > (0:ℝ), f ≤ β/32 → ∀ d ≥ (0:ℝ),
    ∀ᶠ N in atTop, ∀ M ≥ N, Board.PathInputs W φ m B J R f d N M hβ →
      ScalarWindow W φ m B J R f d C N M hβ := by
  filter_upwards [third_windows W φ m b hB hT hβ (R:=R),
    mean_windows W φ m b hB hT (R:=R),tilt_windows W φ m b hB hT (R:=R),
    eventually_ge_atTop (0:ℝ)] with J ht hm hv hj C hC f hf hf' d hd
  obtain ⟨T,hT'⟩ := eventually_atTop.1 ((Cubic.Feed.early q.beta).and
    (Cubic.Feed.early (show 0 < β/4 by linarith only [q.beta])))
  filter_upwards [ht f hf hf' d hd,hm f hf d hd,hv f hf d hd,Meter.Trace.fixed_windows,
    Cubic.Feed.Scalar.Drift.price_limit,eventually_ge_atTop T,eventually_ge_atTop J,
    eventually_ge_atTop (800:ℝ),eventually_ge_atTop C,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    grows.eventually (eventually_ge_atTop (320*R)),
    grows.eventually (eventually_ge_atTop (64*(J+40))),
    grows.eventually (eventually_ge_atTop C)]
    with N hw h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ M hM h
  obtain ⟨hl,hr⟩ := hT' M (h₅.trans hM)
  obtain ⟨he,hc⟩ := scalar_spacing hr (zero_lt_one.trans_le hw.wide.1) hM
  exact ⟨h,hw,h₁,h₂,h₃,h₄ hw.wide,hf,hC,h₁₂,h₈.trans hc,h₉,hl,hr,h₇.trans hM,
    h₆.trans hM,h₁₀,hR,hj,h₁₁,he⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
