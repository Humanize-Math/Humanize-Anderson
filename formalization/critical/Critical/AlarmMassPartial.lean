import Critical.AlarmMassBootstrap

/-! The inverse variance estimate at an interior time of a smooth
piece, using only costs up to that time. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Set Finset MeasureTheory
set_option maxHeartbeats 850000

theorem Arc.restrict_right {A a d : ℝ} {B E : ℝ → ℝ} (h : Arc A a d B E)
    {t : ℝ} (ht : t ∈ Icc a d) : Arc A a t B E :=
  ⟨ht.1,h.cont.mono (Icc_subset_Icc_right ht.2),h.error.mono (Icc_subset_Icc_right ht.2),
    fun _ hu => h.flow _ ⟨hu.1,hu.2.trans_le ht.2⟩⟩

namespace Run
variable {A q H L K c : ℝ} (r : Run A q)
  {i : ℕ} (hi : i < r.n) {x : ℝ} (hx : x ∈ Icc (r.time i) (r.time (i+1)))

def part (i : ℕ) (x : ℝ) := ∫ t in r.time i..x, |r.E i t|

theorem before_last {j : ℕ} (hj : j ≤ r.n) : r.time j ≤ r.time r.n := by
  induction hj using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (r.smooth j hj).ordered.trans ih

include hi hx

theorem part_clock (hA : 0 < A) (hc : 0 < c)
    (hu : c+(r.spent i + r.part i x) ≤ q) :
    c ≤ r.B i x ∧ A/q + r.time 0 - x -
      A/c^2 * (r.spent i + r.part i x) ≤ A / r.B i x := by
  have hp : 0 ≤ r.part i x := intervalIntegral.integral_nonneg hx.1 (fun _ _ => abs_nonneg _)
  have he := (r.smooth i hi).restrict_right hx
  have hh : c+r.spent i ≤ q := by linarith only [hu,hp]
  have hb : c+r.part i x ≤ r.start i := by linarith only [hu,r.lower hA i hi.le]
  have hl : r.start i-r.B i x ≤ r.part i x := he.lower hA (right_mem_Icc.mpr hx.1)
  have ht : |A/r.start i+r.time i-(A/q+r.time 0)| ≤ A/c^2*r.spent i :=
    (r.through i hi.le).clock hA hc hh i le_rfl
  have ht' : |A/r.B i x+x-(A/r.start i+r.time i)| ≤ A/c^2*r.part i x :=
    he.clock hA hc hb
  exact ⟨by linarith only [hb,hl],by linarith only [(abs_le.mp ht).1,(abs_le.mp ht').1]⟩

theorem part_bound
    (h : ∀ t ∈ Ioo (r.time i) x, |r.E i t| ≤ r.envelope H L t) :
    r.part i x ≤ r.primitive H L x-r.primitive H L (r.time i) := by
  have hc : Continuous (r.envelope H L) := by unfold envelope; fun_prop
  have hu := hc.intervalIntegrable (r.time i) x (μ := volume)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => r.primitive_deriv H L t) hu]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hx.1
    (((r.smooth i hi).restrict_right hx).error.abs.intervalIntegrable_of_Icc hx.1) hu h

theorem through_part (hL : 0 < L)
    (ht : r.time r.n - r.time 0 ≤ 2*L) (hn : (r.n:ℝ) ≤ K*L)
    (h₀ : |r.start 0-q| ≤ H)
    (hj : ∀ j < i, r.jump j ≤ H/L)
    (he : ∀ j < i, ∀ t ∈ Icc (r.time j) (r.time (j+1)),
      |r.E j t| ≤ r.envelope H L t)
    (hr : ∀ t ∈ Ioo (r.time i) x, |r.E i t| ≤ r.envelope H L t) :
    r.spent i + r.part i x ≤ (5+K)*H := by
  have hp := (abs_nonneg _).trans h₀
  have hj' : ∑ j ∈ range i, r.jump j ≤ K*H := by
    refine (sum_le_sum (s := range i) (fun j h => hj j (mem_range.mp h))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi.le).trans hn)
      (div_nonneg hp hL.le)).trans_eq (by field_simp; ring)
  let f (j : ℕ) := r.primitive H L (r.time j)
  have hs : ∑ j ∈ range i, r.error j ≤ ∑ j ∈ range i, (f (j+1)-f j) := by
    refine sum_le_sum ?_
    intro j hj
    have hu := mem_range.mp hj
    have hb := hu.trans hi
    exact r.part_bound hb (right_mem_Icc.mpr (r.smooth j hb).ordered)
      (fun t hh => he j hu t (Ioo_subset_Icc_self hh))
  rw [sum_range_sub f] at hs
  have hy : x ≤ r.time r.n := hx.2.trans (r.before_last hi)
  have hw : H/L*(x-r.time 0) ≤ 2*H :=
    (mul_le_mul_of_nonneg_left (by linarith only [ht,hy] : x-r.time 0 ≤ 2*L)
      (div_nonneg hp hL.le)).trans_eq (by field_simp; ring)
  have h₁ := mul_nonneg hp (Real.exp_pos (-(x-r.time 0))).le
  have h₂ := mul_nonneg hp (Real.exp_pos (-(r.time r.n-r.time 0))).le
  have h₃ := mul_le_of_le_one_right hp
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr hy)))
  have hb := r.part_bound hi hx hr
  have h₄ : r.primitive H L x-r.primitive H L (r.time 0) ≤ 4*H := by
    unfold primitive
    simp only [sub_self,neg_zero,Real.exp_zero,mul_one]
    linarith only [hw,h₁,h₂,h₃]
  unfold f at hs
  rw [spent,sum_add_distrib]
  linarith only [h₀,hs,hb,h₄,hj']

end Run
end Critical.Shield.Alarm.Mass
