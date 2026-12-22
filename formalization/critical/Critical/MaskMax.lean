import Critical.MaskSwitch

/-! The smooth maximum in (T:score). Its uniform approximation
and stability estimates have no dependence on the number of probes. -/
noncomputable section
namespace Critical.Shield
open Finset Real
open scoped ContDiff
set_option maxHeartbeats 480000

variable {m : ℕ} [NeZero m]

def sharp (m : ℕ) := 1 + Real.log m

def total (x : Fin m → ℝ) := ∑ i, Real.exp (sharp m * x i)

def score (x : Fin m → ℝ) := Real.log (total x / m) / sharp m

theorem sharp_pos (m : ℕ) [NeZero m] : 0 < sharp m := by
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hm)

theorem total_pos (x : Fin m → ℝ) : 0 < total x :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

private theorem num_pos (m : ℕ) [NeZero m] : 0 < (m:ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)

theorem score_eq (x : Fin m → ℝ) :
    score x = (Real.log (total x) - Real.log m) / sharp m := by
  have hm := num_pos m
  rw [score,Real.log_div (total_pos x).ne' hm.ne']

theorem score_smooth : ContDiff ℝ ∞ (score (m := m)) := by
  have hm := num_pos m
  have hs : ContDiff ℝ ∞ (total (m := m)) :=
    ContDiff.sum (fun i _ => (contDiff_const.mul (contDiff_apply ℝ ℝ i)).exp)
  exact ((hs.div_const (m:ℝ)).log
    (fun x => (div_pos (total_pos x) hm).ne')).div_const _

theorem score_lower (x : Fin m → ℝ) (i : Fin m) : x i - 1 ≤ score x := by
  have hl : Real.exp (sharp m * x i) ≤ total x :=
    single_le_sum (f := fun j => Real.exp (sharp m * x j))
      (fun j _ => (Real.exp_pos _).le) (mem_univ i)
  have he := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at he
  rw [score_eq,le_div_iff₀ (sharp_pos _)]
  unfold sharp at *
  linarith only [he]

theorem score_upper (x : Fin m → ℝ) {a : ℝ} (h : ∀ i, x i ≤ a) : score x ≤ a := by
  have hm := num_pos m
  have hb : total x / m ≤ Real.exp (sharp m*a) := by
    rw [div_le_iff₀ hm,mul_comm]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h i) (sharp_pos m).le))
  rw [score,div_le_iff₀ (sharp_pos _),mul_comm]
  exact (Real.log_le_log (div_pos (total_pos x) hm) hb).trans_eq (Real.log_exp _)

theorem score_shift (x y : Fin m → ℝ) {a : ℝ} (h : ∀ i, x i ≤ y i + a) :
    score x ≤ score y + a := by
  have hb : total x ≤ total y * Real.exp (sharp m*a) := by
    rw [total,total,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← Real.exp_add,← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h i) (sharp_pos m).le)
  have he := Real.log_le_log (total_pos x) hb
  rw [Real.log_mul (total_pos y).ne' (Real.exp_pos _).ne',Real.log_exp] at he
  rw [score_eq,score_eq,div_le_iff₀ (sharp_pos _),add_mul,div_mul_cancel₀ _ (sharp_pos _).ne']
  linarith only [he]

theorem score_stable (x y : Fin m → ℝ) {a : ℝ} (h : ∀ i, |x i - y i| ≤ a) :
    |score x - score y| ≤ a := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (score_shift _ _ fun i =>
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i)).1),
    sub_le_iff_le_add'.mpr (score_shift _ _ fun i =>
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i)).2)⟩

def share (x : Fin m → ℝ) (i : Fin m) := Real.exp (sharp m*x i) / total x

theorem share_pos (x : Fin m → ℝ) (i : Fin m) : 0 < share x i :=
  div_pos (Real.exp_pos _) (total_pos x)

theorem share_sum (x : Fin m → ℝ) : ∑ i, share x i = 1 := by
  simp only [share,← sum_div]
  exact div_self (total_pos x).ne'

theorem score_deriv {x : ℝ → Fin m → ℝ} {a : ℝ} {v : Fin m → ℝ}
    (h : ∀ i, HasDerivAt (fun t => x t i) (v i) a) :
    HasDerivAt (fun t => score (x t)) (∑ i, share (x a) i * v i) a := by
  have hsum : HasDerivAt (fun t => total (x t))
      (∑ i, Real.exp (sharp m*x a i) * (sharp m*v i)) a :=
    HasDerivAt.sum (u := univ) (A := fun i t => Real.exp (sharp m*x t i))
      (fun i _ => ((h i).const_mul (sharp m)).exp)
  have hc := (((hsum.log (total_pos _).ne').sub_const (Real.log m)).div_const (sharp m))
  simp_rw [score_eq]
  convert hc using 1
  rw [Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold share
  field_simp [(sharp_pos m).ne',(total_pos (x a)).ne']
  ring

end Critical.Shield
