import Critical.TransitMomentSolve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPadChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


private theorem pad_radius (p : Fit N A θ) (hj : j ≤ k₀)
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
theorem pad_charge (ρ : State) (hj : j ≤ k₀)
    (hr : Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ j)
    (hz : T.matrix k₀ (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) = 0) :
    T.D j (Tangent.Match.trial a b w.2.1.2.1 (1,ρ)) ≤
      4*(1+C)*Real.exp (-6*A/25) := by
  have h₀ := (resolved_finish h p hg hq he hf hi ht ρ).mpr hz
  have hc := h.ready.constant
  exact ((resolved h p hg hq he hf hi ht).all_decay ρ h₀ j hj).trans
    (mul_le_mul_of_nonneg_left (pad_radius p hj hr) (by positivity))

theorem pad_absorb (C : ℝ) :
    ∀ᶠ A in atTop, ∀ D, D ≤ 4*(1+C)*Real.exp (-6*A/25) →
      Real.exp (A/8)*D + Real.exp (-A/7) ≤ Real.exp (-A/9) := by
  have hu : Tendsto (fun A : ℝ => 4*(1+C)*Real.exp (-((6/25-1/8-1/9)*A)) +
      Real.exp (-((1/7-1/9)*A))) atTop (𝓝 0) := by
    have hh {c : ℝ} (hc : 0 < c) : Tendsto (fun A : ℝ => Real.exp (-(c*A))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hc)
    simpa only [mul_zero,add_zero] using
      ((hh (show (0:ℝ) < 6/25-1/8-1/9 by norm_num)).const_mul (4*(1+C))).add
        (hh (show (0:ℝ) < 1/7-1/9 by norm_num))
  filter_upwards [hu.eventually (ge_mem_nhds zero_lt_one)] with A ha D hd
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le) _).trans ?_
  have h₀ := mul_le_mul_of_nonneg_right ha (Real.exp_pos (-A/9)).le
  rw [one_mul,add_mul,mul_assoc (4*(1+C)),←Real.exp_add,←Real.exp_add] at h₀
  rw [mul_left_comm,←Real.exp_add]
  rw [show -((6/25-1/8-1/9:ℝ)*A) + -A/9 = A/8 + -6*A/25 by ring,
    show -((1/7-1/9:ℝ)*A) + -A/9 = -A/7 by ring] at h₀
  exact h₀

end Shooting
end Critical.Shield.Method.Vary
