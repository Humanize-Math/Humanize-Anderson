import Critical.JointPeelStep
import FixedMass.NonlinearScheduleRemainder

/-! The budget of a short suffix. The inverse-square allocation is
summable even at the shortened last mesh interval. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set

def fraction (j i : ℕ) := (1:ℝ)/((j:ℝ)-i+1) - 1/((j:ℝ)-i+2)

theorem fraction_eq {i j : ℕ} (h : i ≤ j) :
    fraction j i = 1 / (((j:ℝ)-i+1)*((j:ℝ)-i+2)) := by
  have hh : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast h)
  unfold fraction
  field_simp
  ring

theorem fraction_pos {i j : ℕ} (h : i ≤ j) : 0 < fraction j i := by
  have hh : 0 ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast h)
  rw [fraction_eq h]; positivity

theorem fraction_sum {j k : ℕ} (h : k ≤ j) :
    ∑ i ∈ Finset.Ico k (j+1), fraction j i ≤ 1 := by
  have he (n : ℕ) (hn : k ≤ n) : ∑ i ∈ Finset.Ico k n, fraction j i =
      1/((j:ℝ)-n+2) - 1/((j:ℝ)-k+2) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [Finset.sum_Ico_succ_top hi, ih, fraction, Nat.cast_succ,
        show (j:ℝ)-(i+1)+2=(j:ℝ)-i+1 by ring]
      ring
  rw [he _ (Nat.le_succ_of_le h),Nat.cast_succ,show (j:ℝ)-(j+1)+2=1 by ring,one_div,
    inv_one]
  have hh : 0 ≤ (j:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast h)
  exact sub_le_self _ (by positivity)

private theorem dev {f N z : ℝ} (hf : 0 < f) (hn : 1 ≤ N)
    (hz : roughThreshold f N 4 ≤ z) : f^2*(1+Real.log N)^8 ≤ N*z^2 := by
  have hp := zero_lt_one.trans_le hn
  have hh := Real.log_nonneg hn
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (threshold hf hn).le hz 2) hp.le
  rw [roughThreshold,mul_pow,mul_pow,← Real.rpow_mul_natCast hp.le,
    show (-1/2:ℝ)*(↑(2:ℕ)) = -1 by norm_num,Real.rpow_neg_one] at ht
  refine le_trans (le_of_eq ?_) ht
  field_simp
  ring

theorem absorb {C d f : ℝ} (hd : 0 < d) (hf : 0 < f) :
    ∀ᶠ N in atTop, ∀ {z}, roughThreshold f N 4 ≤ z →
      C*(1+Real.log N)*Real.exp (-(2*d*N*z^2)) ≤ Real.exp (-(d*N*z^2)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (C/(d*f^2))] with N hn hl
  intro z hz
  have h := dev hf hn hz
  have hp := Real.log_nonneg hn
  have hs : C ≤ (1+Real.log N)*(d*f^2) := (div_le_iff₀ (by positivity)).mp
    (hl.trans (le_add_of_nonneg_left zero_le_one))
  have hs' : C*(1+Real.log N) ≤ d*N*z^2 := by
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+Real.log N)).trans ?_
    have he := pow_le_pow_right₀ (le_add_of_nonneg_right hp) (by decide : 2 ≤ (8:ℕ))
    have hh := (mul_le_mul_of_nonneg_left he (sq_nonneg f)).trans h
    linarith only [mul_le_mul_of_nonneg_left hh hd.le]
  have he := hs'.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end PointCut
end Critical.Shield.Method

