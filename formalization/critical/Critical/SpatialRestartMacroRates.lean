import Critical.TangentDuoPrices

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace Room
open Cubic.Warm Even Even.Pieces Board
open Alarm.OffBall
variable {F D₁ c t H : ℝ} {i l : ℕ} {p : Ends}

theorem terminal_count {β : ℝ} (hβ : 0 < β) (K : ℝ) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {l : ℝ}, 0 ≤ l → l ≤ K*A →
      l*((2*(A^(d+3)+2)+1)^4*Real.exp (-(β)*A)) ≤ Real.exp (-(β/2)*A) := by
  let k := 1 + (d+3)*4
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ)
    (β/2) (half_pos hβ)).const_mul (K*7^4)
  rw [mul_zero] at ht
  have h : ∀ᶠ A in atTop, K*7^4*(A^k*Real.exp (-(β/2)*A)) ≤ 1 := by
    simpa only [Real.rpow_natCast,neg_mul] using ht.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with A ha hu l hl hb
  have hx : 2*(A^(d+3)+2)+1 ≤ 7*A^(d+3) := by linarith only [one_le_pow₀ ha (n:=d+3)]
  have he := mul_le_mul hb (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 4) (Real.exp_pos (-(β)*A)).le)
    (by positivity) (hl.trans hb)
  refine he.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(β/2)*A)).le
  rw [show -(β)*A = -(β/2)*A + -(β/2)*A by ring,Real.exp_add]
  rw [show k = 1 + (d+3)*4 by rfl,pow_add,pow_one,pow_mul] at h₁
  linarith only [h₁]


theorem terminal_margin {β : ℝ} (hn : 1 ≤ N) (ha : 0 < A) (hβ : 2048 ≤ β*A)
    (hc : 0 < c) (hb : c*D₁ ≤ β/128) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (hr : R ≤ D₁*A*Real.exp t) :
    2*(Real.exp (β*A/128)*H/(radiusTime t)^3)*Real.exp (-(β*A/32)) ≤
      Cubic.Warm.reach N*H/(radiusTime t)^3/4 * Cubic.Warm.loss N c F (radiusTime t) R/4 := by
  have ht := Mass.pos t
  have hx : c*(R/Real.sqrt (radiusTime t)) ≤ β*A/128 := by
    rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mpr hr) hc.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right hb ha.le])
  have hg : Real.exp (-(β*A/128)) ≤ Cubic.Warm.loss N c F (radiusTime t) R := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg hx)) ?_
    exact (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_rpow hn hf)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  have he : 32 * (Real.exp (β*A/128) * Real.exp (-(β*A/32))) ≤ Real.exp (-(β*A/128)) := by
    have hu : 32 ≤ Real.exp (β*A/64) := by
      linarith only [Real.add_one_le_exp (β*A/64),hβ]
    refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hp : 1 ≤ Cubic.Warm.reach N := Real.one_le_rpow hn (by norm_num)
  have hy := (he.trans hg).trans (le_mul_of_one_le_left ((Real.exp_pos _).le.trans hg) hp)
  have h₁ := mul_le_mul_of_nonneg_right hy (show 0 ≤ H/(radiusTime t)^3 by positivity)
  have h₂ := div_le_div_of_nonneg_right h₁ (show (0:ℝ) ≤ 16 by norm_num)
  convert h₂ using 1 <;> ring

end Room
end Gauge
end Critical.Shield.Method.Vary
