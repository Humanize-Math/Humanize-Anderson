import Critical.TransitHeatScalar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def sectionSum (p r : ℕ) (u : ℕ → X) : X :=
  ∑ l ∈ Finset.range (r+1), ((-1:ℂ)^l * (r.choose l:ℂ)) • u (p+l)

def recover (n : ℕ) (u : ℕ → X) : X :=
  ∑ k ∈ Finset.range (2*n+1), if n ≤ k then
    ((2*n).choose k : ℂ) • sectionSum (k-n) (2*n-k) u else 0

theorem recover_map (n : ℕ) (u : ℕ → X) (L : X →L[ℂ] Y) :
    L (recover n u) = recover n (fun k => L (u k)) := by
  rw [recover,recover,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · rw [map_smul,sectionSum,sectionSum,map_sum]
    exact congrArg (fun v => ((2*n).choose k : ℂ) • v)
      (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
  exact map_zero _

theorem recover_sub (n : ℕ) (u v : ℕ → X) :
    recover n u - recover n v = recover n (fun k => u k - v k) := by
  simp only [recover,sectionSum,smul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split <;> simp only [sub_zero]

theorem section_bound (p r : ℕ) (u : ℕ → X) {M : ℝ} (h : ∀ l ≤ r, ‖u (p+l)‖ ≤ M) :
    ‖sectionSum p r u‖ ≤ 2^r*M := by
  have he : (∑ l ∈ Finset.range (r+1), (r.choose l : ℝ)) = 2^r := by
    simpa only [one_pow,one_mul,one_add_one_eq_two] using binomial_total r 1
  rw [← he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [norm_smul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
    (Nat.cast_nonneg _)

theorem recover_bound (n : ℕ) (u : ℕ → X) {M : ℝ} (hM : 0 ≤ M) (h : ∀ k ≤ n, ‖u k‖ ≤ M) :
    ‖recover n u‖ ≤ 9^n*M := by
  have he : (∑ k ∈ Finset.range (2*n+1), (2:ℝ)^(2*n-k) * ((2*n).choose k:ℝ)) = 9^n := by
    rw [binomial_total,pow_mul]
    norm_num
  rw [← he,Finset.sum_mul,recover]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hu := Finset.mem_range.mp hk
  by_cases hl : n ≤ k
  · rw [if_pos hl,norm_smul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (section_bound _ _ u (M := M)
      (fun l h₁ => h _ (by omega))) (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [if_neg hl,norm_zero]
  positivity

theorem section_scalar (m r : ℕ) (p : ℂ) (z : ℂ) :
    sectionSum m r (fun k => p^k*z) = p^m * (1-p)^r * z := by
  rw [sub_eq_add_neg,add_comm (1:ℂ),add_pow,Finset.mul_sum,Finset.sum_mul,sectionSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul,pow_add,show -p = (-1:ℂ)*p from (neg_one_mul _).symm,mul_pow,one_pow]
  ring

theorem recover_scalar (n : ℕ) (p : ℝ) (z : ℂ) :
    recover n (fun k => (p:ℂ)^k*z) = (scalar n p:ℂ)*z := by
  rw [recover,scalar,Complex.ofReal_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : n ≤ k
  · rw [if_pos h,if_pos h,section_scalar,smul_eq_mul]
    push_cast
    ring
  simp only [if_neg h,Complex.ofReal_zero,zero_mul]

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
