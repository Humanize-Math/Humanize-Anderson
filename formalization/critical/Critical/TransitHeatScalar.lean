import Critical.TransitPointHeat

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatScalarInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


/-- Polynomial inverse of a half heat time. The degree is n even
though it is convenient to use the 2n-th binomial formula. -/
def scalar (n : ℕ) (p : ℝ) :=
  ∑ k ∈ Finset.range (2*n+1), if n ≤ k then
    p^(k-n) * (1-p)^(2*n-k) * ((2*n).choose k : ℝ) else 0

def residue (n : ℕ) (p : ℝ) :=
  ∑ k ∈ Finset.range (2*n+1), if n ≤ k then 0 else
    p^k * (1-p)^(2*n-k) * ((2*n).choose k : ℝ)

theorem identity (n : ℕ) (p : ℝ) :
    p^n * scalar n p + residue n p = 1 := by
  rw [scalar,residue,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Eq.trans ?_ ((add_pow p (1-p) (2*n)).symm.trans (by simp))
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : n ≤ k
  · rw [if_pos hk,if_pos hk,add_zero,← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [if_neg hk,if_neg hk,mul_zero,zero_add]

private theorem residual (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ residue n p ∧ residue n p ≤ 1 := by
  have hc := sub_nonneg.mpr hu
  constructor
  · refine Finset.sum_nonneg fun k _ => ?_
    split <;> positivity
  · have hh : 0 ≤ scalar n p := by
      refine Finset.sum_nonneg fun k _ => ?_
      split <;> positivity
    exact (le_add_of_nonneg_left (mul_nonneg (pow_nonneg hp _) hh)).trans (identity n p).le

theorem binomial_total (n : ℕ) (a : ℝ) :
    (∑ k ∈ Finset.range (n+1), a^(n-k) * (n.choose k : ℝ)) = (1+a)^n := by
  simp only [add_pow,one_pow,one_mul]

private theorem small (n : ℕ) (p : ℝ) (hp : 7/8 ≤ p) (hu : p ≤ 1) :
    residue n p ≤ (1/2:ℝ)^n := by
  have hc : 0 ≤ p := by linarith only [hp]
  have h₀ := sub_nonneg.mpr hu
  have h₁ : 1-p ≤ 1/8 := by linarith only [hp]
  have hs : (∑ k ∈ Finset.range (2*n+1), ((2*n).choose k : ℝ)) = 4^n := by
    simpa only [one_pow,one_mul,pow_mul,show ((1:ℝ)+1)^2=4 by norm_num] using
      binomial_total (2*n) 1
  have he : (1/2:ℝ)^n =
      ∑ k ∈ Finset.range (2*n+1), (1/8:ℝ)^n * ((2*n).choose k : ℝ) := by
    rw [← Finset.mul_sum,hs,← mul_pow]
    norm_num
  rw [he,residue]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : n ≤ k
  · rw [if_pos hk]
    positivity
  rw [if_neg hk]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc hu)).trans
    ((pow_le_pow_left₀ h₀ h₁ _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))

theorem error (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    |p^n - scalar n p * p^(2*n)| ≤ (7/8:ℝ)^n := by
  have he : p^n - scalar n p * p^(2*n) = p^n * residue n p := by
    rw [two_mul,pow_add,show residue n p = 1 - p^n * scalar n p from eq_sub_of_add_eq' (identity n p)]
    ring
  obtain ⟨hl,hr⟩ := residual n p hp hu
  rw [he,abs_of_nonneg (by positivity)]
  rcases le_total p (7/8) with h|h
  · exact (mul_le_of_le_one_right (pow_nonneg hp _) hr).trans (pow_le_pow_left₀ hp h n)
  exact (mul_le_of_le_one_left hl (pow_le_one₀ hp hu)).trans
    ((small n p h hu).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n))

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
