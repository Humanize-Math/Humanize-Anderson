import Critical.SeedPacking
import Mathlib.Analysis.SpecificLimits.Normed

/-! Summing a near covariance cost and a separated exponential error.
A unit-width shell in normalized distance is counted by the packing
of the actual torus cells. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory Seed Metric FixedMass PAM4D
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000

def shell (κ : ℝ) (n : ℕ) :=
  Real.exp (-κ*n) * (2*((n:ℝ)+1)+1)^4

def packing (κ : ℝ) := ∑' n, shell κ n

theorem shell_summable {κ : ℝ} (hk : 0 < κ) : Summable (shell κ) := by
  let r := Real.exp (-κ)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hh := ((summable_pow_mul_geometric_of_norm_lt_one 4 hr).add
    (summable_geometric_of_norm_lt_one hr)).mul_left (5^4)
  refine Summable.of_nonneg_of_le (fun n => by unfold shell; positivity) ?_ hh
  intro n
  have ha : Real.exp (-κ*n) = r^n := by
    rw [mul_comm,Real.exp_nat_mul]
  have hb : (2*((n:ℝ)+1)+1)^4 ≤ 5^4*((n:ℝ)^4+1) := by
    rcases n.eq_zero_or_pos with hn | hn
    · norm_num [hn]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (by linarith only [hn'] : 2*((n:ℝ)+1)+1 ≤ 5*n) 4) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num)
  rw [shell,ha]
  refine (mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.exp_pos _).le n)).trans_eq ?_
  ring

variable {w : ℝ} (p : Cover w)

theorem decay_sum (hw : 0 < w) (hu : w ≤ 1) {κ : ℝ} (hk : 0 < κ)
    (x : UnitTorus) :
    (∑ i, Real.exp (-κ*(dist x (p.center i)/w))) ≤ packing κ := by
  classical
  let r (i : Fin p.n) := dist x (p.center i)/w
  let a (i : Fin p.n) := ⌊r i⌋₊
  let s := Finset.univ.image a
  let f (n : ℕ) (i : Fin p.n) := Real.exp (-κ*n) *
    (ball (p.center i) (((n:ℝ)+1)*w)).indicator (fun _ => (1:ℝ)) x
  have hn (n : ℕ) (i : Fin p.n) : 0 ≤ f n i := by
    unfold f
    exact mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hh (i : Fin p.n) : Real.exp (-κ*r i) ≤ ∑ n ∈ s, f n i := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun n => f n i)
      (fun n _ => hn n i) (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have he : x ∈ ball (p.center i) (((a i:ℝ)+1)*w) :=
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (r i))
    change Real.exp (-κ*r i) ≤ f (a i) i
    unfold f
    rw [Set.indicator_of_mem he,mul_one,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (Nat.floor_le (div_nonneg dist_nonneg hw.le)) (by linarith)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) ((shell_summable hk).sum_le_tsum s
    (fun n _ => by unfold shell; positivity))
  intro n _
  unfold f shell
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (p.overlap hw hu (by positivity) x) (Real.exp_pos _).le

theorem row_cost (hw : 0 < w) (hu : w ≤ 1) {κ D M E : ℝ} (hk : 0 < κ)
    (hd : 0 < D) (hm : 0 ≤ M) (he : 0 ≤ E) (x : UnitTorus) (f : Fin p.n → ℝ)
    (near : ∀ i, f i ≤ M)
    (far : ∀ i, D*w ≤ dist x (p.center i) →
      f i ≤ E * Real.exp (-κ*(dist x (p.center i)/w))) :
    (∑ i, f i) ≤ M*(2*D+1)^4 + E*packing κ := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (p.overlap hw hu hd x) hm)
    (mul_le_mul_of_nonneg_left (decay_sum p hw hu hk x) he))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hh : x ∈ ball (p.center i) (D*w)
  · rw [Set.indicator_of_mem hh,mul_one]
    exact (near i).trans (le_add_of_nonneg_right (by positivity))
  · rw [Set.indicator_of_not_mem hh,mul_zero,zero_add]
    exact far i (not_lt.mp hh)

end Critical.Shield.Alarm.Mass
