import Critical.TransitPadCharge
import Critical.TangentThirdIteration

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepRequestFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Shooting
local notation "k₀" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

variable (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
  (he : |Gauge.leading w.2.1| ≤ C)
  (hf : Matched (T.m 0) (T.b 0) C (Gauge.leading w.2.1) N w.2.1.2.1 a b)
  (hi : T.Initial ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)
  (ht : T.Iteration ((h.geometry p hg hq).budget h.ready) (h.geometry p hg hq).size a b)


private theorem sweep_radius (p : Fit N A θ) (hj : j ≤ k₀)
    (hr : Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ j) :
    ((r₀) / Tangent.Radii.radius N A θ j) ^ (1/4:ℝ) ≤ Real.exp (-6*A/25) := by
  have hp := zero_lt_one.trans p.positive
  have ha := hp.trans_le p.low
  have he : N^(1/100:ℝ) ≤ Real.exp (A/100) := by
    rw [Real.rpow_def_of_pos hp,Real.exp_le_exp]
    linarith only [p.low,Real.log_le_sub_one_of_pos hp]
  have hu := p.first.2.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  refine (Real.rpow_le_rpow
    (div_pos (p.pos (Nat.zero_le _)) (p.pos hj)).le
    (div_le_div₀ (by positivity) hu (Real.exp_pos _ ) hr) (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [←Real.exp_add,←Real.exp_sub,←Real.exp_mul,Real.exp_le_exp]
  linarith only [ha]

include he hf hi ht in
theorem sweep_request (ρ : State) (hj : j ≤ k₀)
    (hr : Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ j)
    (hz : T.matrix k₀ (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) = 0) :
    let e := h.geometry p hg hq
    let d₀ := e.budget h.ready
    let X := Tangent.Match.trial a b w.2.1.2.1 (1,ρ)
    d₀.W j * (Readings.size e.size (1,ρ) + peak d₀ (T.series X)) ≤
      4*(1+C)*Real.exp (-6*A/25) := by
  intro e d₀ X
  let v := resolved h p hg hq he hf hi ht
  have h₀ : v.hit ρ := (resolved_finish h p hg hq he hf hi ht ρ).mpr hz
  have hc := h.ready.constant
  have hL : Tangent.height (v.p.budget v.ready) (v.series ρ) v.p.size ρ.1 ρ.2.1 ‖ρ.2.2‖ ≤ 4*(1+C) :=
    ((v.chain ρ).height_control (v.end_at ρ h₀)).trans
      (mul_le_of_le_one_right (by positivity : 0 ≤ 4*(1+C)) v.input_le)
  have he' : Readings.size e.size (1,ρ) + peak d₀ (T.series X) ≤ 4*(1+C) := by
    unfold Readings.size
    simp only [abs_one,one_mul]
    exact hL
  rw [mul_comm]
  exact mul_le_mul he' (sweep_radius p hj hr) (d₀.weight _ hj).le (by positivity)

end Shooting
end Critical.Shield.Method.Vary
