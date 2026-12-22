import Critical.Insertion

/-! The common Bernoulli parameter in the trace interpolation (§6).
All probabilities here are finite polynomials, including at the endpoints.
The absolute derivative is controlled by flipping one cell at a time. -/
noncomputable section
namespace Critical.Cells
open Finset
set_option maxHeartbeats 600000
variable {n : ℕ}
abbrev Mask (n : ℕ) := Fin n → Bool

def prob : Bool → ℝ → ℝ
  | true, t => t
  | false, t => 1-t

def sign : Bool → ℝ
  | true => 1
  | false => -1

theorem derivative (b : Bool) (t : ℝ) : HasDerivAt (prob b) (sign b) t := by
  cases b
  · exact (hasDerivAt_id' t).const_sub 1
  · exact hasDerivAt_id' t

def weight (x : Mask n) (t : ℝ) := ∏ i, prob (x i) t

theorem weight_nonneg (x : Mask n) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ weight x t := by
  refine prod_nonneg fun i _ => ?_
  cases x i
  · exact sub_nonneg.mpr ht.2
  · exact ht.1

theorem total (n : ℕ) (t : ℝ) : ∑ x : Mask n, weight x t = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun _ b => prob b t)
  unfold weight Mask
  rw [← he]
  exact prod_eq_one fun i _ => by rw [Fintype.sum_bool]; simp [prob]

def toggle (i : Fin n) (x : Mask n) := Function.update x i (!(x i))

theorem toggle_twice (i : Fin n) (x : Mask n) : toggle i (toggle i x) = x := by
  simp [toggle]

def swap (i : Fin n) : Equiv.Perm (Mask n) :=
  ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩

private theorem pair (i : Fin n) (f g : Mask n → ℝ)
    (h : ∀ x, f x + f (toggle i x) = g x + g (toggle i x)) :
    ∑ x, f x = ∑ x, g x := by
  have he := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => h x)
  rw [sum_add_distrib, sum_add_distrib] at he
  have hc (p : Mask n → ℝ) : ∑ x, p (toggle i x) = ∑ x, p x := Equiv.sum_comp (swap i) p
  rw [hc f,hc g] at he
  linarith

def difference (F : Mask n → ℝ) (i : Fin n) (x : Mask n) :=
  F (Function.update x i true) - F (Function.update x i false)

def mean (F : Mask n → ℝ) (t : ℝ) := ∑ x, weight x t * F x

def slope (F : Mask n → ℝ) (t : ℝ) := ∑ i, mean (difference F i) t

def cost (F : Mask n → ℝ) (t : ℝ) := ∑ i : Fin n, mean (fun x => |difference F i x|) t

private def others (i : Fin n) (x : Mask n) (t : ℝ) :=
  ∏ j ∈ univ.erase i, prob (x j) t

private theorem split (i : Fin n) (x : Mask n) (t : ℝ) :
    weight x t = others i x t * prob (x i) t :=
  (prod_erase_mul univ (fun j => prob (x j) t) (mem_univ i)).symm

private theorem single (F : Mask n → ℝ) (t : ℝ) (i : Fin n) :
    (∑ x, others i x t * sign (x i) * F x) = mean (difference F i) t := by
  apply pair i
  intro x
  have hother : others i (toggle i x) t = others i x t := by
    refine prod_congr rfl fun j hj => ?_
    rw [toggle,Function.update_of_ne (mem_erase.mp hj).1]
  have hfix : Function.update x i (x i) = x := by simp
  rw [split i x, split i (toggle i x),hother]
  simp only [toggle, difference, Function.update_self,Function.update_idem]
  cases hx : x i <;> rw [hx] at hfix <;> simp only [sign,prob,Bool.not_false,Bool.not_true,hfix] <;> ring

theorem mean_derivative (F : Mask n → ℝ) (t : ℝ) :
    HasDerivAt (mean F) (slope F t) t := by
  have hw (x : Mask n) : HasDerivAt (fun y => weight x y * F x)
      ((∑ i, others i x t * sign (x i)) * F x) t := by
    exact (HasDerivAt.finset_prod (u := univ) (f := fun i => prob (x i))
      (f' := fun i => sign (x i)) (fun i _ => derivative _ t)).mul_const _
  have h := HasDerivAt.sum (u := univ) (A := fun x y => weight x y * F x)
    (A' := fun x => (∑ i, others i x t * sign (x i)) * F x) (fun x _ => hw x)
  simp only [sum_mul] at h
  rw [sum_comm] at h
  simp_rw [single] at h
  exact h

theorem slope_bound (F : Mask n → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |slope F t| ≤ cost F t := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (weight_nonneg x ht)]

theorem mean_endpoint (F : Mask n → ℝ) (b : Bool) :
    mean F (if b then 1 else 0) = F (fun _ => b) := by
  unfold mean
  rw [sum_eq_single (fun _ => b)]
  · cases b <;> simp [weight,prob]
  · intro x _ hx
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ b := by
      by_contra! h
      exact hx (funext h)
    rw [split i]
    have hz : prob (x i) (if b then 1 else 0) = 0 := by
      cases b <;> cases he : x i <;> simp [he,prob] at hi ⊢
    rw [hz,mul_zero,zero_mul]
  · simp

theorem zero (F : Mask n → ℝ) : mean F 0 = F (fun _ => false) := mean_endpoint F false
theorem one (F : Mask n → ℝ) : mean F 1 = F (fun _ => true) := mean_endpoint F true

end Critical.Cells
