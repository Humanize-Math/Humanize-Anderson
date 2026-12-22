import Critical.SpatialBound
import Critical.ResetFixed
import Critical.ResetContact

/-! The spatial estimate at a fixed-reference face of a common gauge.
All constants in the increment estimates are uniform over admissible
masses and faces; the exceptional scales are chosen per sample. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β M B J A : ℝ} {q : Plan β} {m : Method q.setup}

def FixedControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A : ℝ) : Prop :=
  ∃ κ E C H : ℝ, 0 ≤ κ ∧ 0 ≤ E ∧
    ∀ᶠ M : ℝ in atTop, ∀ (s : Gauge W φ m B M) {x : Trajectory.Body} {j : ℕ} {t : ℝ},
      Trajectory.Body.Safe β J M x → Face (s.sample x) t j → priorSafe (s.sample x) P j →
      nearCap (s.sample x) P (A*(s.sample x).i.variance)
        (coupling (s.sample x).i.strength (s.sample x).i.ε) j t →
      ∀ y : Contact (Space Ω) β, Solution (s.sample x) j t y →
        ∃ D, MeasurableSet D ∧ (supply P).real D ≤ Real.exp (-8*M) ∧
          ∀ z ∉ D, Spatial.History (y.fixedResponse z) (s.sample x).τ β M κ E C H

theorem FixedControl.estimate (h : FixedControl W φ m B J A) :
    ∀ᶠ M : ℝ in atTop, ∀ (s : Gauge W φ m B M) {x : Trajectory.Body} {j : ℕ} {t : ℝ},
      Trajectory.Body.Safe β J M x → Face (s.sample x) t j → priorSafe (s.sample x) P j →
      nearCap (s.sample x) P (A*(s.sample x).i.variance)
        (coupling (s.sample x).i.strength (s.sample x).i.ε) j t →
      ∀ y : Contact (Space Ω) β, Solution (s.sample x) j t y →
        Spatial.Estimate (supply P) y.fixedResponse (s.sample x).τ β M := by
  obtain ⟨κ,E,C,H,hk,hE,ht⟩ := h
  filter_upwards [ht,Spatial.eventual_estimate q.beta hk hE H C] with M hm he
  intro s x j t hx hf hp hc y hy
  exact he _ _ _ (hm s hx hf hp hc y hy)

end Critical.Shield.Reset
