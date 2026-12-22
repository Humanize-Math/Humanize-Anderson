import PaperAlignment.DampedDecay

/-! No assumption on the auxiliary velocity is needed after solving the
terminal system. The mass velocity is estimated in the original units. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance dampedSpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem detector_velocity (p : Fit N A θ) (hg : 0 < g) (hu : g ≤ 1) (hc : 0 ≤ C)
    (ht : |Tangent.cost C| + 1 ≤ A) (hl : 184*(1+C) ≤ A)
    (hd : |d| ≤ 1) {v : State} (h : Decays N A θ C g d T v) :
    ‖direction v‖ ≤ Real.exp (8*A) := by
  obtain ⟨_,_,_,_,_,_,hm,hq,hk,_⟩ := h
  have hn := p.positive
  have ha := hn.trans_le p.low
  have hp := zero_lt_one.trans ha
  have hs : |v.1| * (r₀)^2 ≤ 2*N := by
    change |-v.1| * _ ≤ _ at hm
    rwa [abs_neg] at hm
  have hmass : |v.1| ≤ Real.exp (8*A) := by
    have h₀ := pow_le_pow_left₀ (by positivity) (input_radii p).1 2
    have h₁ := (mul_le_mul_of_nonneg_left h₀ (abs_nonneg v.1)).trans hs
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (Real.exp (-A)/2)^2)
    refine h₁.trans ?_
    rw [div_pow,← Real.exp_nat_mul,← mul_div_assoc,← Real.exp_add]
    push_cast
    have he : 8*A ≤ Real.exp (8*A+2*(-A)) := by
      have h₂ := Real.add_one_le_exp (3*A)
      have h₃ := pow_le_pow_left₀ (by linarith : 0 ≤ 3*A+1) h₂ 2
      rw [← Real.exp_nat_mul] at h₃
      push_cast at h₃
      rw [show 8*A+2*(-A) = 2*(3*A) by ring]
      nlinarith only [h₃,sq_nonneg (3*A-1),ha]
    linarith only [he,p.low]
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hn.le (by norm_num : (-1/200:ℝ) ≤ 0)
  have he : A ≤ Real.exp (8*A) := by linarith only [Real.add_one_le_exp (8*A),hp]
  have hq₀ : g^2 ≤ g := by rw [sq];exact mul_le_of_le_one_right hg.le hu
  have hq₁ : (g^2)^2 ≤ g := (pow_le_pow_left₀ (sq_nonneg _) hq₀ 2).trans hq₀
  have hq' : |v.2.1| ≤ A := by
    change |-2*g*v.2.1 + d*(g^2)^2| ≤ _ at hq
    have h₁ : Tangent.cost C*(g^2)^2*N^(-1/200:ℝ) ≤ |Tangent.cost C| * g := by
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) ((mul_le_of_le_one_right (sq_nonneg _) hpow).trans hq₁)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hn.le) _)) (abs_nonneg _)
    have h₂ : |d*(g^2)^2| ≤ g := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg (g^2))]
      exact (mul_le_of_le_one_left (sq_nonneg _) hd).trans hq₁
    have h₃ := abs_sub (-2*g*v.2.1+d*(g^2)^2) (d*(g^2)^2)
    rw [add_sub_cancel_right,abs_mul,abs_mul,abs_neg,abs_of_pos hg,abs_of_pos zero_lt_two] at h₃
    apply le_of_mul_le_mul_left _ hg
    linarith only [h₃,h₂,hq,h₁,mul_le_mul_of_nonneg_right ht hg.le,mul_pos hp hg]
  have hk' : ‖v.2.2‖ ≤ A := by
    change ‖-v.2.2‖ ≤ _ at hk
    rw [norm_neg] at hk
    refine hk.trans ?_
    rw [mul_assoc]
    exact (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right (sq_nonneg _) hpow).trans (hq₀.trans hu))).trans hl
  rw [direction,Prod.norm_def,Prod.norm_def,norm_one,norm_zero,Prod.norm_def,Prod.norm_def,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (ha.le.trans he) (max_le (max_le hmass (max_le (hq'.trans he) (hk'.trans he)))
    (Real.exp_pos _).le)

end Shooting
end Critical.Shield.Method.Vary
