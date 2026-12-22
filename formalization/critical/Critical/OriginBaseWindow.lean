import Critical.OriginObserved
import Critical.OriginInitial

/-! Uniform hypotheses for removing the frequency truncation at
the rounded microscopic radius, on a physical strip. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotOriginBaseWindowInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

open Tangent.Origin TwoLoop.Return

namespace Gauge

def BaseWindow (φ : UnitTorusMollifier) (β J N : ℝ) : Prop :=
  ∀ {w : Input} {A θ : ℝ}, w ∈ Plate β J A → β ≤ 1/100000000 → Fit N A θ →
    Small (root N) w.2.1.2.1 (stretch N A θ (-w.1)) →
    let ε := Real.exp (-(-w.1))
    let ℓ := stretch N A θ (-w.1)
    Prices φ ε (root N) ∧ 0 < (ε*ℓ)^2 ∧ (ε*ℓ)^2 ≤ 1 ∧ matrixCube (G w.2.1) (1/8) ∧
      ∃ H, InitialSeries φ ε ℓ (G w.2.1) (leading w.2.1) H

theorem base_window (φ : UnitTorusMollifier) (β J : ℝ) :
    ∀ᶠ N in atTop, BaseWindow φ β J N := by
  obtain ⟨H,_,h⟩ := initial_series φ
  filter_upwards [h,prices φ,eventually_ge_atTop (4096:ℝ)] with N hN hv hn
  intro w A θ hp hu p hs ε ℓ
  have hn' := zero_lt_one.trans p.positive
  obtain ⟨hl,hh⟩ := Plate.limits hp (hn'.le.trans p.low)
  have he := p.low.trans hl
  have hd := leading_le hp.2.2 (by linarith only [hu]) (hn'.trans_le he)
  have hG : matrixCube (G w.2.1) (2/Real.sqrt N) := by
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn')
      (Real.sqrt_le_sqrt he)).trans (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have hr : ℓ^6 ≤ Real.sqrt N := by
    rw [← fifty hn']
    exact (pow_le_pow_left₀ (zero_le_one.trans hs.lower) hs.upper 6).trans
      ((pow_mul (root N) 2 6).ge.trans (pow_le_pow_right₀ hs.unit (by decide : 2*6 ≤ 50)))
  have hl' : 0 < ℓ := zero_lt_one.trans_le hs.lower
  have hε : 0 < ε := Real.exp_pos _
  have hx : ℓ ≤ Real.exp (-w.1) :=
    hs.upper.trans (((pow_le_pow_right₀ hs.unit (by decide : 2 ≤ 100)).trans_eq (hundred hn')).trans
      (by linarith only [he,Real.add_one_le_exp (-w.1)]))
  have hy : ε*ℓ ≤ 1 := by
    rw [show ε = (Real.exp (-w.1))⁻¹ from Real.exp_neg _,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact hx
  refine ⟨hv he,by positivity,pow_le_one₀ (by positivity) hy,?_,
    H,hN he hs.lower hr hG hG hd.1 ((le_abs_self _).trans hd.2) (leading_det hd.1)⟩
  have h₀ : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  exact fun k l => (hG k l).trans ((div_le_iff₀ (by linarith only [h₀])).mpr (by linarith only [h₀]))

end Gauge
end Critical.Shield.Method.Vary
