import Critical.TransitArcScalarSplits
import Critical.TransitArcScalarStrip

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarContactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {h}

variable {H : ℝ}

open Cubic.Warm
open Cubic.Feed.Scalar (base mark Splits Errors residual)
open LinearFlow.Meter.Trace (FixedWindow)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Evidence.base_bound {V : Cubic.Channels (ℕ → Ω)}
    (e : Evidence law₀ V (radiusTime y) N σ)
    (hn : Wide N) :
    |Cubic.Feed.Scalar.base law₀ V| ≤ 1/Tangent.Origin.root N^99 := by
  obtain ⟨U,hu,hv,hc,_⟩ := e
  have hp := zero_lt_one.trans_le hn.1
  have hd : 0 ≤ Cubic.allowanceScale N := by unfold Cubic.allowanceScale; positivity
  have hh : ‖Cubic.Feed.C law₀ (bands U) 0‖ ≤ Cubic.allowanceScale N*(1/Real.sqrt N)^2 :=
    Cubic.Warm.read_bound (by positivity) ((hu.ordinary₂ hu (0,0) (0,0)).trans hc.second)
  rw [hv,Cubic.Feed.Scalar.base_shift] at hh
  exact (Complex.abs_re_le_norm _).trans (hh.trans hn.external.2)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Evidence.fixed_errors {Y : ℝ → Cubic.Channels (ℕ → Ω)}
    (e : Evidence law₀ (Y y) (radiusTime y) N σ)
    (hn : Wide N) (hs : 0 < σ) {a₁ : RealAxis.HeatSymbol}
    (hloop : Cubic.Feed.Loops law₀ a₁ y Y) (hfix : FixedWindow N)
    (hL : ‖L‖ ≤ 1) (ha : ‖a‖ ≤ Meter.radius) (hw₀ : ‖a‖ ≤ Tangent.Origin.root N/N)
    (hy : Real.sqrt (radiusTime y) ≤ 1/N)
    (hval : Splits law₀ a₁ (Y y) y σ L (Cubic.Feed.Scalar.residual N r y/8)) :
    Errors law₀ a₁ (Y y) σ N (Meter.leading a) (Meter.leadingMark a L) r y := by
  have hp := zero_lt_one.trans_le hn.1
  have hN : 12 ≤ N := by
    have hh : 1 ≤ Tangent.Origin.root N := by linarith only [hn.2.1]
    have h₀ := (le_self_pow₀ hh (by decide : (100:ℕ) ≠ 0)).trans_eq (Tangent.Origin.hundred hp)
    linarith only [h₀,hn.2.1]
  have hu : radiusTime y ≤ 1/12 := by
    have hh := hy.trans (one_div_le_one_div_of_le (by norm_num) hN)
    rw [← Real.sq_sqrt (Alarm.Mass.pos y).le]
    exact (pow_le_of_le_one (Real.sqrt_nonneg _) (hh.trans (by norm_num))
      (by decide : (2:ℕ) ≠ 0)).trans hh
  obtain ⟨hd,he⟩ := hfix a L (Alarm.Mass.pos y) hy ha hw₀ hL
  have hb := e.base_bound hn
  obtain ⟨U,hU,hV,hC,_⟩ := e
  have hv := Cubic.Feed.Scalar.small hC hU hV hn hs
  exact Cubic.Feed.Scalar.absorb hn hb hv hd he ((hval.contractions hloop hu).trans_eq (by ring))

end Room
end Gauge
end Critical.Shield.Method.Vary
