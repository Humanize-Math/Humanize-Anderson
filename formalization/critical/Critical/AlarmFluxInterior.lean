import Critical.AlarmMassPartial
import Critical.AlarmMassScale
import Critical.AlarmMassSlots

/-! A uniform reciprocal clock at interior times. The lower variance
bound follows from the same absolute costs used at the endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Set MeasureTheory
set_option maxHeartbeats 700000

variable {A q N b D β ε : ℝ} (r : Run A q)

theorem Run.interior {i : ℕ} (hi : i < r.n) {x : ℝ}
    (hx : x ∈ Icc (r.time i) (r.time (i+1)))
    (hA : 0 < A) (hl : 0 < N) (hq : 1 ≤ N*q)
    (he : N*r.total ≤ ε) (hs : ε ≤ 1/2) :
    0 < r.B i x ∧
    |A/(N*r.B i x) - (A/q-(x-r.time 0))/N| ≤ 4*A*ε := by
  have hp : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans_le hq) hl.le
  have hu : q/2+r.total ≤ q := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [he,hs,hq]
  have h₁ : r.part i x ≤ r.error i := by
    have hc := (r.smooth i hi).error.abs
    have ha := (hc.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
      (μ := volume) hx.1
    have hb := (hc.mono (Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
      (μ := volume) hx.2
    rw [Run.error,← intervalIntegral.integral_add_adjacent_intervals ha hb]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hx.2 (fun _ _ => abs_nonneg _))
  have h₂ : r.spent i + r.part i x ≤ r.total := by
    refine le_trans ?_ (r.spent_le (i+1) hi)
    rw [r.spent_step]
    exact add_le_add le_rfl (h₁.trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hb : q/2+r.part i x ≤ r.start i := by linarith only [hu,h₂,r.lower hA i hi.le]
  have hc : 0 < r.B i x := (half_pos hp).trans_le
    (r.part_clock hi hx hA (half_pos hp) (by linarith only [hu,h₂])).1
  refine ⟨hc,?_⟩
  have ht := r.clock hA (half_pos hp) hu i hi.le
  have ht' : |A/r.B i x+x-(A/r.start i+r.time i)| ≤ A/(q/2)^2*r.part i x :=
    ((r.smooth i hi).restrict_right hx).clock hA (half_pos hp) hb
  have hr : |A/r.B i x + x - (A/q+r.time 0)| ≤ A/(q/2)^2*r.total := by
    refine (abs_sub_le _ (A/r.start i+r.time i) _).trans ((add_le_add ht' ht).trans ?_)
    rw [← mul_add,add_comm (r.part i x)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  rw [show A/(N*r.B i x) - (A/q-(x-r.time 0))/N =
        (A/r.B i x + x - (A/q+r.time 0))/N by field_simp; ring,
    abs_div,abs_of_pos hl]
  refine (div_le_div_of_nonneg_right hr hl.le).trans ?_
  rw [show A/(q/2)^2*r.total/N = 4*A*(N*r.total)/(N*q)^2 by field_simp; ring]
  exact (div_le_self (mul_nonneg (by positivity) (mul_nonneg hl.le r.nonneg))
    (one_le_pow₀ hq)).trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem coefficient_interior (hA : 0 < A) (hu : A ≤ 100) (hβ : 0 < β) (hn : 0 < N)
    (hb : 0 < b) (hd : β/3*N ≤ D) (hs : ε ≤ β/2400)
    (h : |A/(N*b) - D/N| ≤ 4*A*ε) :
    b ≤ 1200/β/N ∧ |2*loop A*b - 1/(4*D)| ≤ (3600/β^2)*ε/N := by
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h)
    (by positivity : 0 < 4*A)
  have hc : β/6 ≤ A/(N*b) := by
    have hh := (le_div_iff₀ hn).mpr hd
    linarith only [hh,(abs_le.mp h).1,mul_le_mul_of_nonneg_right hu he,hs]
  have hnb : N*b ≤ 1200/β := by
    rw [le_div_iff₀ hβ]
    linarith only [(le_div_iff₀ (mul_pos hn hb)).mp hc,hu]
  refine ⟨(le_div_iff₀ hn).mpr (by rwa [mul_comm]),?_⟩
  have hd' : 0 < D := (by positivity : 0 < β/3*N).trans_le hd
  rw [show 2*loop A*b - 1/(4*D) =
    -((A/(N*b)-D/N)*(N*b))/(4*A*D) by unfold loop; field_simp; ring,
    abs_div,abs_neg,abs_mul,abs_of_pos (mul_pos hn hb),abs_of_pos (by positivity : 0 < 4*A*D)]
  refine (div_le_div_of_nonneg_right (mul_le_mul h hnb (by positivity) (by positivity))
    (by positivity : 0 ≤ 4*A*D)).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < 4*A*(β/3*N)) (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq ?_
  field_simp
  ring

end Critical.Shield.Alarm.Mass

