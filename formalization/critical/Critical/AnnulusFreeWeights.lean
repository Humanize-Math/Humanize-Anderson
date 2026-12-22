import Critical.AnnulusFreeAverage

/-! Quadratic temperatures on the lattice.  A second centred difference
of the product contains two first differences, so the annulus may have
width of order the square root of the next spatial scale. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open scoped ComplexConjugate
set_option maxHeartbeats 440000

variable {ι : Type*} [Fintype ι] {A B D M : ℝ} {f g : ι → ℝ}

def Cost (f : ι → ℝ) (A : ℝ) : Prop := (∑ i, f i ^ 2) ≤ A^2

theorem Cost.add (hf : Cost f A) (hg : Cost g B) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Cost (f+g) (A+B) := by
  unfold Cost at *
  have ht : (∑ i, f i * g i) ≤ A*B := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
      (mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith

theorem Cost.sub (hf : Cost f A) (hg : Cost g B) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    Cost (f-g) (A+B) := by
  rw [sub_eq_add_neg]
  exact hf.add (g:=-g) (by simpa only [Cost, Pi.neg_apply,neg_sq] using hg) ha hb

def entry (M : ℝ) (x y : ι → ℂ) (i : ι) := M * (conj (x i) * y i).re

theorem product (M : ℝ) {x y : ι → ℂ}
    (hx : ∀ i, ‖x i‖ ≤ A)
    (hy : (∑ i, (M * ‖y i‖)^2) ≤ B^2) : Cost (entry M x y) (A*B) := by
  unfold Cost
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [entry,mul_pow, mul_pow, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← mul_pow]
  apply sq_le_sq'
  · have hb := Complex.abs_re_le_norm (conj (x i) * y i)
    rw [norm_mul, RCLike.norm_conj] at hb
    exact (neg_le_neg (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))).trans
      (abs_le.mp hb).1
  · have hb := Complex.abs_re_le_norm (conj (x i) * y i)
    rw [norm_mul, RCLike.norm_conj] at hb
    exact (abs_le.mp hb).2.trans (mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _))

variable [AddCommGroup ι] {x y : ι → ℂ}

def diff (x : ι → ℂ) (a i : ι) := x (i+a) - x i
def curl (x : ι → ℂ) (a i : ι) := x (i+a) + x (i-a) - 2*x i

structure Data (M : ℝ) (x : ι → ℂ) (D : ℝ) : Prop where
  bound : ∀ i, ‖x i‖ ≤ D
  square : (∑ i, (M * ‖x i‖)^2) ≤ D^2

theorem move (hx : Data M x D) (hy : Data M y D)
    {a : ι} (hx' : Data M (diff x a) A) (hy' : Data M (diff y a) A)
    (hd : 0 ≤ D) (ha : 0 ≤ A) :
    Cost (fun i => entry M x y (i+a) - entry M x y i) (2*D*A) := by
  have he : (fun i => entry M x y (i+a) - entry M x y i) =
      entry M (fun i => x (i+a)) (diff y a) + entry M (diff x a) y := by
    ext i
    simp only [Pi.add_apply,entry,diff,map_sub,Complex.mul_re,Complex.sub_re,Complex.sub_im]
    ring
  rw [he,show 2*D*A = D*A + A*D by ring]
  exact (product M (fun i => hx.bound (i+a)) hy'.square).add
    (product M hx'.bound hy.square) (by positivity) (by positivity)

theorem bend (hx : Data M x D) (hy : Data M y D)
    {a : ι} (hp : Data M (diff x a) A) (hq : Data M (diff y a) A)
    (hr : Data M (diff x (-a)) A) (hs : Data M (diff y (-a)) A)
    (hx' : Data M (curl x a) B) (hy' : Data M (curl y a) B)
    (hd : 0 ≤ D) (hb : 0 ≤ B) :
    Cost (fun i => entry M x y i - (entry M x y (i+a) + entry M x y (i-a))/2)
      (D*B + A^2) := by
  let f i := entry M x y i - (entry M x y (i+a) + entry M x y (i-a))/2
  have he : (fun i => (-2:ℝ) * f i) =
      (entry M x (curl y a) + entry M (curl x a) y)
        + (entry M (diff x a) (diff y a) + entry M (diff x (-a)) (diff y (-a))) := by
    ext i
    simp only [f,Pi.add_apply,entry,curl,diff,sub_eq_add_neg,map_add,map_neg,
      two_mul,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.add_re,Complex.add_im]
    ring
  have ha := mul_self_nonneg A
  have hl := (product M hx.bound hy'.square).add
    (product M hx'.bound hy.square) (by positivity) (by positivity)
  have hh := (product M hp.bound hq.square).add
    (product M hr.bound hs.square) ha ha
  have h := hl.add hh (by positivity) (add_nonneg ha ha)
  rw [← he] at h
  simp only [Cost,mul_pow,← Finset.mul_sum] at h
  change (∑ i, f i ^ 2) ≤ (D * B + A ^ 2) ^ 2
  linarith

end Critical.Tangent.FreeSum.Weight
