import Critical.TransitArcMeanContact
import Critical.TangentFlowSourceMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMeanChannelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y




open Tangent
variable {E : Set (ℕ → Ω)} {Y U : (ℕ → Ω) → UnitTorusOperator}

theorem channel_mean {v₁ : State} (hE : MeasurableSet E) (hi : Integrable U ν₀)
    (hu : ∀ᵐ z ∂(ν₀).restrict E, U z = responseForm (c₀) z v₁ (Y z))
    (k : Grid 4) :
    (∫ z in E, Meter.signal t₀ (kinetic w.2.1) U k z ∂ν₀) =
      (∫ z, (Cubic.readings (c₀).a (c₀).b.V v₁ E Y (-(c₀).s) k k).tangent z ∂ν₀).re := by
  let ℓ := observable (c₀) k k
  let F := fun z => ℓ (U z)
  have he : (Cubic.readings (c₀).a (c₀).b.V v₁ E Y (-(c₀).s) k k).tangent =ᵐ[ν₀]
      E.indicator F := by
    filter_upwards [ae_imp_of_ae_restrict hu] with z hz
    by_cases hz₀ : z ∈ E
    · rw [response_read _ _ _ _ hz₀,Set.indicator_of_mem hz₀]
      unfold F
      rw [hz hz₀]
    rw [moving_entry,movingColumn,Set.indicator_of_not_mem hz₀,Set.indicator_of_not_mem hz₀,
      inner_zero_right,smul_zero]
  have hi' : Integrable F ν₀ := ℓ.integrable_comp hi
  rw [integral_congr_ae he,integral_indicator hE]
  refine Eq.trans ?_ (integral_re (hi'.integrableOn (s:=E)))
  exact integral_congr_ae (.of_forall fun z => (p.span_observable h k (U z)).symm)

end Shot
end Gauge
end Critical.Shield.Method.Vary
