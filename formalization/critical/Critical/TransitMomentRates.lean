import Critical.TransitMomentFlight
import Critical.TransitWideProof

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Gauge
open TwoLoop.Return.Difference

def FlightRates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) : Prop :=
  ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} {M : ℝ} (d : Board s w N θ M),
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    let g := w.2.1.2.1
    0 < g →
    (∀ X, d.validThird X 0) ∧
    ∀ a b, |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 → |b| ≤ (2+C)*(g^2)^2 →
      (d.price d.cumulant d.fourth).SlopeInputs N g C a b

theorem flight_rates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ D : ℝ, 0 < D ∧ ∀ {C : ℝ}, D ≤ C → ∀ᶠ N in atTop, ∀ {R : ℝ},
      StrongSafe W φ m B J R N → FlightRates W φ m B J R N C := by
  obtain ⟨D,hD,hd⟩ := Shot.first_uniform W φ m B J hu
  refine ⟨D,hD,?_⟩
  intro C hc
  have hc' := hD.le.trans hc
  filter_upwards [hd hc,Shot.rates_initial W φ m hm B J hu,
    Shot.third_uniform_initial W φ m hm B J hu hc',
    Shot.fourth_uniform W φ m B J hu hc'] with N hf h₂ h₃ h₄
  intro R hs A θ s w M d hp hy g hg
  obtain ⟨hstart,hfail⟩ := hs s d.room hp hy d.fit
  have hh := h₂ d.room d.fit hp hstart hfail
  refine ⟨d.start_valid hh,?_⟩
  intro a b ha hb
  have he := h₃ d.room d.fit hp hstart hfail a b ha hb
  have hi := h₄ d.room d.fit hp hstart
    (hfail.trans (Real.exp_le_exp.mpr (by linarith only [s.pos] : -100*A ≤ -A)))
  obtain ⟨h₁,h₂',h₃',h₄'⟩ := hi.2 a b ha hb
  refine ⟨?_,hi.1,h₁,h₂',h₃',h₄',?_⟩
  · rw [d.price_at _ _ (Nat.zero_le _),d.charge_first]
    exact (hf d.room d.fit hp hstart).2 a b ha hb
  refine s.table_initial d.fit d.small d.room (d.bills 0 0) hg ?_
  simp only [table,min_eq_left (Nat.zero_le _)]
  exact he

end Gauge

end Critical.Shield.Method.Vary
