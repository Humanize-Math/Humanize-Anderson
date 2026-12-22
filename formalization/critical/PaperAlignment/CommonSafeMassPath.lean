import PaperAlignment.CommonSafeTiltPath
import PaperAlignment.CommonSafeMassRead
import Critical.SpatialRestartTiltMassRates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeMassPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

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


open Cubic.Warm
open Cubic.Feed (duoScale Wide ZeroTest tangentSize)
local notation "Input" => ℝ × State × State
local notation "Op" => UnitTorusOperator
variable {U : (ℕ → Ω) → Op} {p₀ : Shot.MotionData g U} {c₀ d₀ f : ℝ}


open Cubic.Feed.Scalar
open scoped ComplexConjugate


variable [StandardBorelSpace Ω] [Nonempty Ω]
omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem safe_mass_template (hm : MovingProbes m)
    (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hn : Wide N) (hx : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50)
    (ht : radiusTime y ≤ 1/N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) :
    let V := h.records s₀ X j y
    let H₀ := Tangent.Origin.root N
    |Cubic.Feed.Scalar.mark law₀ V σ| ≤ 1/H₀^75 →
    Cubic.Ordered.tiers law₀ V H₀ (1/Real.sqrt N) (duoScale N σ) r y →
    PairReadings law₀ V N σ r y L →
    radiusTime y * ‖Cubic.Feed.Z law₀ V 0‖ ≤ 1/H₀^99 →
    radiusTime y * ‖Cubic.Feed.B law₀ V 0‖ ≤ σ*(1/H₀^29) →
    |radiusTime y * h.plainFeed s₀ X j y - 2*continuum*Cubic.Feed.Scalar.base law₀ V| ≤
        Drift.price*Drift.safePlainSlice N r y ∧
    |radiusTime y * h.massFeed s₀ X j y / σ -
      Drift.direction (Cubic.Feed.Scalar.base law₀ V) (Cubic.Feed.Scalar.mark law₀ V σ) L| ≤ Drift.price*markedSlice N r y := by
  intro V H₀ hv₀ hq hr hz hb
  have hp := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  exact Drift.safe_real_test hn (safe_near_heat h hn hx) ht hs hl hp hv₀ hq hr hz hb
omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem safe_mass_rates (hm : MovingProbes m)
    (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hn : Wide N) (hc : Drift.price ≤ Tangent.Origin.root N) (hx : ‖kinetic x‖ ≤ 1/Tangent.Origin.root N^50)
    (ht : radiusTime y ≤ 1/N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) :
    let V := h.records s₀ X j y
    let H₀ := Tangent.Origin.root N
    |Cubic.Feed.Scalar.mark law₀ V σ| ≤ 1/H₀^75 →
    Cubic.Ordered.tiers law₀ V H₀ (1/Real.sqrt N) (duoScale N σ) r y →
    PairReadings law₀ V N σ r y L →
    radiusTime y * ‖Cubic.Feed.Z law₀ V 0‖ ≤ 1/H₀^99 →
    radiusTime y * ‖Cubic.Feed.B law₀ V 0‖ ≤ σ*(1/H₀^29) →
    let b := Cubic.Feed.Scalar.base law₀ V
    let v := Cubic.Feed.Scalar.mark law₀ V σ
    HasDerivAt (fun z => (Cubic.Feed.Z law₀ (h.records s₀ X j z) 0).re)
      (h.plainFeed s₀ X j y) y ∧
    HasDerivAt (fun z => (Cubic.Feed.B law₀ (h.records s₀ X j z) 0).re / σ)
      (h.massFeed s₀ X j y / σ) y ∧
    |radiusTime y * h.plainFeed s₀ X j y - 2*Drift.massModel b| ≤ cornerCost N r y 46 ∧
    |radiusTime y * (h.massFeed s₀ X j y / σ) - 2*Drift.massTilt b v L| ≤
      cornerCost N r y 15 := by
  intro V H₀ hv₀ hq hr hz hb b v
  have ht' : Drift.SafeTest law₀ (Readout.reference h.data) V N σ r y L :=
    h.safe_mass_template hw hm s₀ X hj hy hn hx ht hs hl hv₀ hq hr hz hb
  refine ⟨h.plainMass_deriv hw hm s₀ X hj hy,?_,ht'.rates hn hc⟩
  have he : (fun z => (Cubic.Feed.B law₀ (h.records s₀ X j z) 0).re) =
      h.massSignal s₀ X j := by
    funext z
    rw [massSignal,Cubic.paired,TwoLoop.Return.Difference.Fourth.even_zero]
    rfl
  change HasDerivAt ((fun z => (Cubic.Feed.B law₀ (h.records s₀ X j z) 0).re) / fun _ => σ) _ y
  rw [he]
  exact (h.massSignal_deriv hw hm s₀ X hj hy).div_const σ

end Room
end Gauge
end Critical.Shield.Method.Vary
