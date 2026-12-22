import Critical.TransitArcBackSignal
import Critical.TransitArcScalarReverseDecay

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

theorem Series.scaled_scalar {A D : ℝ} (h : Series μ a t V) (ha : 0 ≤ A) (hf : ZeroTest μ t V A)
    (hz : radiusTime t * ‖Z μ V 0‖ ≤ D) :
    radiusTime t * ‖raw μ a t V 0‖ ≤ A/4 + 4*D*(radiusTime t*‖B μ V 0‖) := by
  have ht := (pos t).le
  have hp : ‖P μ a t V 0‖ ≤ 2*D := by
    rw [P,norm_mul]
    refine (mul_le_mul_of_nonneg_right (coeff_bound a t 0) (norm_nonneg _)).trans ?_
    linarith only [hz]
  let z := 2*P μ a t V 0*B μ V 0
  have he := norm_add_le (raw μ a t V 0 - z) z
  rw [sub_add_cancel] at he
  refine (mul_le_mul_of_nonneg_left he ht).trans ?_
  rw [mul_add]
  refine add_le_add (h.base ha hf) ?_
  unfold z
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
    (norm_nonneg (B μ V 0))) ht]

end Critical.Tangent.Cubic.Feed
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformFeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open scoped ComplexConjugate
open Cubic.Feed (ZeroTest)
open TwoLoop.Return.Difference.Fourth

include hw in
theorem massFeed_scaled (hm : MovingProbes m) (s₀ : ℝ) (X : Bloc)
    (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j) (ha : 0 ≤ A)
    (hz : radiusTime y*‖Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ ≤ D₀)
    (hf : ZeroTest law₀ y (h.records s₀ X j y) A) :
    radiusTime y*‖h.massFeed s₀ X j y‖ ≤ A/4 + 4*D₀*(radiusTime y*‖h.massSignal s₀ X j y‖) := by
  have he := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  rw [massFeed,Cubic.force,even_zero,Real.norm_eq_abs,h.massSignal_norm hw s₀ X hj y]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Alarm.Mass.pos y).le).trans
    (he.scaled_scalar ha hf hz)

end Room
end Gauge
end Critical.Shield.Method.Vary
