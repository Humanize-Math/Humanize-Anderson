import Critical.AnnulusFreeKernel

/-! The leading constant and first-order terms of the two convolutions.
Symmetric averaging cancels the affine part of the row weights exactly. -/
noncomputable section
namespace Critical.Tangent.FreeSum
set_option maxHeartbeats 360000

variable {n L : ℕ} (hm : 4*L ≤ n) {D : ℝ}

def conv (hm : 4*L ≤ n) (f : Cell n → ℝ) (i : Cell n) := ∑ j, p hm i j * f j

def delta (hm : 4*L ≤ n) (f : Cell n → ℝ) (i : Cell n) := f i - conv hm f i

theorem conv_sub (f g : Cell n → ℝ) : conv hm (f-g) = conv hm f - conv hm g := by
  ext i
  simp only [conv,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem uniform_square {α : Type*} [Fintype α] (hl : 0 < L)
    (F : α → Step L → ℝ) (h : ∀ d, (∑ i, F i d ^ 2) ≤ D ^ 2) :
    (∑ i, ((size L^2)⁻¹ * ∑ d, F i d)^2) ≤ D^2 := by
  have hs := size_pos hl
  have hp := sq_pos_of_pos hs
  have hb (i : α) : (∑ d, F i d)^2 ≤ size L^2 * ∑ d, F i d ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Step L => (1:ℝ)) (F i)
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      card_steps] using hc
  simp only [mul_pow,← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i)
    (sq_nonneg _)) ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => h d) hp.le)
    (sq_nonneg _)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_steps,← mul_assoc (size L ^ 2),← sq (size L ^ 2),
    ← mul_assoc,← mul_pow,inv_mul_cancel₀ hp.ne',one_pow,one_mul]

variable [NeZero n]

theorem conv_square (hl : 0 < L) (f : Cell n → ℝ) (h : (∑ i, f i ^ 2) ≤ D ^ 2) :
    (∑ i, conv hm f i ^ 2) ≤ D ^ 2 := by
  simp_rw [conv,p_apply]
  refine uniform_square hl (fun i d => f (i+offset hm d)) ?_
  intro d
  exact (Equiv.sum_comp (Equiv.addRight (offset hm d)) (fun j => f j ^ 2)).trans_le h

def second (hm : 4*L ≤ n) (f : Cell n → ℝ) (i : Cell n) (d : Step L) :=
  f i - (f (i+offset hm d)+f (i-offset hm d))/2

theorem delta_second (hl : 0 < L) (f : Cell n → ℝ) (i : Cell n) :
    delta hm f i = (size L ^ 2)⁻¹ * ∑ d, second hm f i d := by
  have hc : (∑ d : Step L, f (i-offset hm d)) = ∑ d, f (i+offset hm d) := by
    let e : Equiv.Perm (Step L) := ⟨mirror,mirror,mirror_twice,mirror_twice⟩
    have h := Equiv.sum_comp e (fun d => f (i+offset hm d))
    simpa only [e,Equiv.coe_fn_mk,offset_mirror,sub_eq_add_neg] using h
  have hp := sq_pos_of_pos (size_pos hl)
  simp only [second,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib,hc,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_steps]
  rw [delta,conv,p_apply,mul_sub,inv_mul_cancel_left₀ hp.ne']
  ring

theorem delta_square (hl : 0 < L) (f : Cell n → ℝ)
    (h : ∀ d, (∑ i, second hm f i d ^ 2) ≤ D ^ 2) :
    (∑ i, delta hm f i ^ 2) ≤ D ^ 2 := by
  simp_rw [delta_second hm hl]
  exact uniform_square hl (second hm f) h

end Critical.Tangent.FreeSum
