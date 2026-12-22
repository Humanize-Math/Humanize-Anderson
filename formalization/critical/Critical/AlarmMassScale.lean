import Critical.AlarmMassRun

/-! Scale the reciprocal of the variance before taking the limit.
The argument needs a lower bound only on the bare input. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter Topology
set_option maxHeartbeats 550000

variable {A q : ℝ} (r : Run A q)

theorem Run.scaled {L ε : ℝ} (hA : 0 < A) (hl : 0 < L)
    (hq : 1 ≤ L*q) (he : L*r.total ≤ ε) (hs : ε ≤ 1/2) :
    |A/(L*r.start r.n) - (A/q/L - (r.time r.n-r.time 0)/L)| ≤ 4*A*ε := by
  have hp : 0 < q := pos_of_mul_pos_right (zero_lt_one.trans_le hq) hl.le
  have hu : r.total ≤ q/2 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [he,hs,hq]
  have hb : 0 < r.start r.n := by
    have hh : q - r.total ≤ r.start r.n := r.lower hA _ le_rfl
    linarith only [hh,hp,hu]
  rw [show A/(L*r.start r.n) - (A/q/L - (r.time r.n-r.time 0)/L) =
      (A/r.start r.n + r.time r.n - (A/q + r.time 0))/L by field_simp; ring,
    abs_div,abs_of_pos hl]
  refine (div_le_div_of_nonneg_right (r.estimate hA hp hu) hl.le).trans ?_
  rw [show A/(q/2)^2*r.total/L = 4*A*(L*r.total)/(L*q)^2 by field_simp; ring]
  exact (div_le_self (mul_nonneg (by positivity) (mul_nonneg hl.le r.nonneg))
    (one_le_pow₀ hq)).trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem limit {F L D m e : ℕ → ℝ} {a M : ℝ}
    (ha : 0 < a) (hm : 0 < M) (hD : Tendsto D atTop (𝓝 a))
    (hu : Tendsto m atTop (𝓝 M)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |D n/(L n*F n)-m n| ≤ 4*D n*e n) :
    Tendsto (fun n => L n*F n) atTop (𝓝 (a/M)) := by
  have hb := (hD.const_mul 4).mul he
  rw [mul_zero] at hb
  have hs : Tendsto (fun n => D n/(L n*F n) - m n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) h hb
  have hi := hs.add hu
  simp only [sub_add_cancel,zero_add] at hi
  refine (hD.div hi hm.ne').congr' ?_
  filter_upwards [hD.eventually (lt_mem_nhds ha)] with n hn
  change D n / (D n / (L n*F n)) = L n*F n
  rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ (ne_of_gt hn)]

end Critical.Shield.Alarm.Mass
