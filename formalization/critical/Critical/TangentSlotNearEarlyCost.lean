import Critical.TangentSlotNearEarly
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotNearEarlyCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

open Cubic (Channels readings)
open Cubic.Warm

open Rings

variable {E P : ℝ} {x y : UnitTorus} {z z' : Z} {f g : H}

def earlyCost (P E s : ℝ) :=
  16*(24*ringGain^2+2)*P^2*Real.sqrt E/s^2

theorem earlyCost_nn (P E s : ℝ) : 0 ≤ earlyCost P E s := by
  unfold earlyCost; positivity

variable {s : ℝ}
theorem early_small (hs : 0 < s) (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1) :
    3*(P/s)*(E/s) ≤ earlyCost P E s ∧ 4*(P/s)*(E/s) ≤ earlyCost P E s := by
  have hn := zero_le_one.trans hp
  have h₁ : E ≤ Real.sqrt E := by
    exact (Real.le_sqrt hE hE).mpr (by nlinarith only [hE,he])
  have h₂ : 4*P ≤ 16*(24*ringGain^2+2)*P^2 := by
    nlinarith only [show 0 ≤ ringGain^2*P^2 by positivity,hp]
  have h₃ : 4*(P/s)*(E/s) ≤ earlyCost P E s := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul h₂ h₁ hE (by positivity)) (sq_nonneg s))
    ring
  exact ⟨le_trans (by linarith only [show 0 ≤ (P/s)*(E/s) by positivity]) h₃,h₃⟩

theorem early_fee {D B Y : ℝ} (hs : 0 < s) (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hy : Y ≤ s*D) (hB : 0 ≤ B) :
    16*Y*((24*ringGain^2+2)*P^2*Real.sqrt E/s^3) +
      3*(P/s)*(E/s)*B ≤ earlyCost P E s*(D+B) := by
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (early_small hs hp hE he).1 hB)
  unfold earlyCost
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 16)) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem early_difference_fee {D B Y : ℝ} (hs : 0 < s) (hp : 1 ≤ P) (hE : 0 ≤ E) (he : E ≤ 1)
    (hy : Y ≤ s*D) (hd : 0 ≤ D) (hB : 0 ≤ B) :
    E/s*(4*Y*(P/s^2)) + 2*(P/s)*(E/s)*B ≤ earlyCost P E s*(D+B) := by
  rw [mul_add]
  have hn := zero_le_one.trans hp
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right
    (le_trans ?_ (early_small hs hp hE he).1) hB)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 4))
        (by positivity)) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (early_small hs hp hE he).2 hd)
    field_simp
    ring
  linarith only [show 0 ≤ (P/s)*(E/s) by positivity]

end Critical.Shield.Method.Vary.Gauge.Shot
