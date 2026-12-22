import Critical.LinearGronwall
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! Running covariance on one smooth interval. The error is paid in
absolute integral, also on the last, possibly shortened, interval. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Set MeasureTheory

set_option maxHeartbeats 550000

variable {A a d c : ℝ} {B E : ℝ → ℝ}

structure Arc (A a d : ℝ) (B E : ℝ → ℝ) : Prop where
  ordered : a ≤ d
  cont : ContinuousOn B (Icc a d)
  error : ContinuousOn E (Icc a d)
  flow : ∀ t ∈ Ioo a d, HasDerivAt B ((B t)^2/A + E t) t

namespace Arc
variable (h : Arc A a d B E)

include h

theorem lower (hA : 0 < A) {t : ℝ} (ht : t ∈ Icc a d) :
    B a - B t ≤ ∫ s in a..d, |E s| := by
  let f := fun u => B u ^ 2 / A + E u
  have hc : ContinuousOn f (Icc a t) :=
    (((h.cont.pow 2).div_const A).add h.error).mono (Icc_subset_Icc_right ht.2)
  have he := (h.error.abs.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
    (μ := volume) ht.1
  have he' := (h.error.abs.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc
    (μ := volume) ht.2
  have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (h.cont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs => h.flow s ⟨hs.1,hs.2.trans_le ht.2⟩)
    (hc.intervalIntegrable_of_Icc (μ := volume) ht.1)
  have hle : (∫ s in a..t, -|E s|) ≤ ∫ s in a..t, f s := by
    refine intervalIntegral.integral_mono_on ht.1 he.neg
      (hc.intervalIntegrable_of_Icc ht.1) ?_
    intro s _
    exact (neg_abs_le (E s)).trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hA.le))
  rw [intervalIntegral.integral_neg,hu] at hle
  rw [← intervalIntegral.integral_add_adjacent_intervals he he']
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => |E s|) ht.2
    (fun _ _ => abs_nonneg _)
  linarith only [hle,hn]

theorem clock (hA : 0 < A) (hc : 0 < c) (hB : c + (∫ s in a..d, |E s|) ≤ B a) :
    |A/B d + d - (A/B a + a)| ≤ A/c^2 * ∫ s in a..d, |E s| := by
  have hb (t : ℝ) (ht : t ∈ Icc a d) : c ≤ B t := by
    linarith only [h.lower hA ht,hB]
  have hp (t : ℝ) (ht : t ∈ Icc a d) := hc.trans_le (hb t ht)
  let f := fun t => A/B t + t
  let g := fun t => -(A/B t^2)*E t
  have hf : ContinuousOn f (Icc a d) :=
    (continuousOn_const.div h.cont (fun t ht => (hp t ht).ne')).add continuousOn_id
  have hg : ContinuousOn g (Icc a d) :=
    (continuousOn_const.div (h.cont.pow 2)
      (fun t ht => pow_ne_zero _ (hp t ht).ne')).neg.mul h.error
  have hd (t : ℝ) (ht : t ∈ Ioo a d) : HasDerivAt f (g t) t := by
    have hu := (hp t (Ioo_subset_Icc_self ht)).ne'
    convert ((hasDerivAt_const t A).div (h.flow t ht) hu).add (hasDerivAt_id' t) using 1
    unfold g
    field_simp
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.ordered hf hd
    (hg.intervalIntegrable_of_Icc (μ := volume) h.ordered)
  have hi := h.error.abs.intervalIntegrable_of_Icc (μ := volume) h.ordered
  change |f d - f a| ≤ _
  rw [← he,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h.ordered).trans
    (intervalIntegral.integral_mono_on h.ordered (hg.abs.intervalIntegrable_of_Icc h.ordered)
      (hi.const_mul _) ?_)
  intro t ht
  change |-(A/B t^2)*E t| ≤ _
  rw [abs_mul,abs_neg,abs_of_nonneg (div_nonneg hA.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hb t ht) _))
    (abs_nonneg _)

end Arc

theorem clock_jump {x y : ℝ} (hA : 0 < A) (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |A/y-A/x| ≤ A/c^2 * |y-x| := by
  have px := hc.trans_le hx
  have py := hc.trans_le hy
  rw [show A/y-A/x = A/(x*y)*(x-y) by field_simp; ring,
    abs_mul,abs_of_pos (by positivity : 0 < A/(x*y)),abs_sub_comm x y]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hc) ?_)
    (abs_nonneg _)
  rw [sq]
  exact mul_le_mul hx hy hc.le px.le

end Critical.Shield.Alarm.Mass
