import Critical.TransitArcScalarLateResponse

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}


variable {T A : ℝ}

theorem restore_response (hs : 0 < σ) (hk : 1 ≤ K) (hn : 0 < N) (ha : 0 ≤ A)
    (h : |response μ a t V (K*σ)| ≤ endSlope A N (1/N) r T t |mark μ V (K*σ)|) :
    |response μ a t V σ| ≤ endSlope (K*A) N (1/N) r T t |mark μ V σ| := by
  have hp := zero_lt_one.trans_le hk
  have hr : response μ a t V σ = K*response μ a t V (K*σ) := by
    unfold response;field_simp;ring
  have hm : mark μ V σ = K*mark μ V (K*σ) := by
    unfold mark;field_simp;ring
  rw [hr,abs_mul,abs_of_pos hp,hm,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
  unfold endSlope
  have he := mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ K*A/N*|mark μ V (K*σ)|)
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end Critical.Tangent.Cubic.Feed.Scalar
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcRestoreInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {h} {e : State} {f d₀ : ℝ}
local notation "endTime" => -β*M







theorem LateResponse.restore {s₀ : ℝ}
    (hlate : h.LateResponse e s₀ N (K*σ) A)
    (hs : 0 < σ) (hk : 1 ≤ K) (hn : 0 < N) (ha : 0 ≤ A) :
    h.LateResponse e s₀ N σ (K*A) := by
  intro n hn' t ht hu
  exact Cubic.Feed.Scalar.restore_response hs hk hn ha (hlate n hn' t ht hu)

end Room
end Gauge
end Critical.Shield.Method.Vary
