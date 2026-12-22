import Critical.TransitArcScalarMeanRecent
import Critical.TransitArcLoopReflection
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSlopeMeanInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem Evidence.mean_cap {V : Cubic.Channels (ℕ → Ω)}
    (e : Evidence law₀ V (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) :
    ‖Tangent.Match.project (Cubic.paired law₀ V)‖ ≤ (H₀)^14*σ := by
  obtain ⟨U,hu₁,hv,_,_,_,ha⟩ := e
  have hp := Alarm.Mass.pos y
  have ht := ((density_mean hu₁ ha).stencil hp).variation
  change Cubic.Variation (Cubic.paired law₀ (bands U)) _ _ _ at ht
  rw [hv,smooth_slots] at ht
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 512)).trans
    ((mul_le_mul_of_nonneg_left (Cubic.Feed.project_unsmooth hp.le hu ht)
      (by norm_num)).trans (hn.low_price hs))

include hw in
theorem mean_speed (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (e : Evidence law₀ (h.records s₀ X j y) (radiusTime y) N σ)
    (hu : radiusTime y ≤ 1/16) (hn : Wide N) (hs : 0 ≤ σ) :
    Cubic.Feed.Scalar.MeanSpeed (fun z => Cubic.paired law₀ (h.records s₀ X j z))
      (fun z => Cubic.force law₀ (Readout.reference h.data) z (h.records s₀ X j z)) N σ y := by
  have he := h.records_balanced hm s₀ X hj hy
  have ha := h.active hj hy
  have hf := h.finite_jet hw hj (forward s₀ x.2.1 X)
  refine ⟨ha.paired_deriv (h.safe_meas hj) hf he,h.scalar_force hw hm s₀ X hj hy e hu hn hs,?_⟩
  obtain ⟨U,h₁,hv,_,hc,hd,_⟩ := e
  have hp := Alarm.Mass.pos y
  have hh := residual_stencil h₁ (matrixCube_of_upper h.data.symm h.data.cube) hv hd
  have ht := duo_force h₁ hv hc hh (ha.sources (h.safe_meas hj) hf he)
    (fun k => Cubic.warm_small hp.le k)
  refine ⟨_,?_,ht⟩
  exact (le_mul_of_one_le_left ht.positive (by norm_num : (1:ℝ) ≤ 2048)).trans
    ((le_mul_of_one_le_left (mul_nonneg (by norm_num) ht.positive)
      (by norm_num : (1:ℝ) ≤ 512)).trans (hn.angular_force hs))

end Room
end Gauge
end Critical.Shield.Method.Vary
