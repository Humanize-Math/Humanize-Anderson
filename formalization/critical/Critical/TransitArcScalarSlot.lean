import Critical.TransitArcMeanContact
import Critical.TangentFlowSourceMean

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcScalarSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem scalar_slot {v₁ : State} (hE : MeasurableSet E) (hi : Integrable U ν₀)
    (hu : ∀ᵐ z ∂(ν₀).restrict E, U z = responseForm (c₀) z v₁ (Y z)) :
    let T := (Cubic.readings (c₀).a (c₀).b.V v₁ E Y (-(c₀).s) 0 0).tangent
    Integrable T ν₀ ∧ ∀ᵐ z ∂ν₀, (T z).re = E.indicator (Meter.signal t₀ (kinetic w.2.1) U 0) z := by
  intro T
  let ℓ := observable (c₀) 0 0
  let F := fun z => ℓ (U z)
  have he : T =ᵐ[ν₀] E.indicator F := by
    filter_upwards [ae_imp_of_ae_restrict hu] with z hz
    unfold T
    by_cases hz₀ : z ∈ E
    · rw [response_read _ _ _ _ hz₀,Set.indicator_of_mem hz₀]
      unfold F
      rw [hz hz₀]
    rw [moving_entry,movingColumn,Set.indicator_of_not_mem hz₀,Set.indicator_of_not_mem hz₀,
      inner_zero_right,smul_zero]
  have hi' : Integrable F ν₀ := ℓ.integrable_comp hi
  refine ⟨(hi'.indicator hE).congr he.symm,?_⟩
  filter_upwards [he] with z hz
  rw [hz]
  by_cases hz₀ : z ∈ E
  · rw [Set.indicator_of_mem hz₀,Set.indicator_of_mem hz₀]
    exact p.span_observable h 0 (U z)
  rw [Set.indicator_of_not_mem hz₀,Set.indicator_of_not_mem hz₀,Complex.zero_re]

end Shot
end Gauge
end Critical.Shield.Method.Vary
