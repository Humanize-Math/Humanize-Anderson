import PaperAlignment.DecaySystem
import Critical.TransitHeatDiscount

/-! Scale losses at the last block of the actual radii. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance dampedDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem input_radii (p : Fit N A θ) :
    Real.exp (-A) / 2 ≤ r₀ ∧ r₀ / radius N A θ k₀ ≤ Real.exp (-A/2) := by
  have hh := p.brackets (Nat.zero_le _)
  rw [p.time_zero] at hh
  have hl := Real.log_nonneg p.positive.le
  have hu := Real.log_le_sub_one_of_pos (zero_lt_one.trans p.positive)
  refine ⟨le_trans ?_ hh.1,?_⟩
  · gcongr; linarith
  have he : radius N A θ k₀ = Real.exp (-A/100) := by
    rw [radius,if_neg (lt_irrefl _)]
  rw [he,div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
  exact hh.2.trans (Real.exp_le_exp.mpr (by linarith only [hu,p.low,p.positive]))

theorem terminal_D (p : Fit N A θ) (hg : 0 < g) (hg' : g ≤ 1) (hc : 0 ≤ C)
    (hu : 4*(1+C)*Real.exp (-A/8) ≤ Real.exp (-A/9))
    {X : Tangent.Match.Velocity MatrixData}
    (hD : T.D k₀ X ≤ 4*(1+C)*(g*N^(-1/50:ℝ))*(r₀/radius N A θ k₀)^(1/4:ℝ)) :
    T.D k₀ X ≤ Real.exp (-A/9) := by
  have hw : g*N^(-1/50:ℝ) ≤ 1 := mul_le_one₀ hg'
    (Real.rpow_nonneg (zero_le_one.trans p.positive.le) _)
    (Real.rpow_le_one_of_one_le_of_nonpos p.positive.le (by norm_num))
  have hr := Real.rpow_le_rpow
    (div_pos (p.pos (Nat.zero_le _)) (p.pos (le_refl _))).le
    (input_radii p).2 (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.exp_mul,show -A/2*(1/4) = -A/8 by ring] at hr
  refine hD.trans (le_trans ?_ hu)
  exact mul_le_mul (mul_le_of_le_one_right (by positivity) hw) hr
    (Real.rpow_nonneg (div_pos (p.pos (Nat.zero_le _)) (p.pos (le_refl _))).le _) (by positivity)

theorem final_margin (C : ℝ) :
    ∀ᶠ A : ℝ in atTop, 4*(1+C)*Real.exp (-A/8) ≤ Real.exp (-A/9) := by
  filter_upwards [Gauge.Room.polynomial_margin (4*(1+C)) 0
    (by norm_num : (1:ℝ)/9 < 1/8)] with A h
  rw [pow_zero,mul_one,show -(1/8)*A = -A/8 by ring,show -(1/9)*A = -A/9 by ring] at h
  exact h

end Shooting
end Critical.Shield.Method.Vary
