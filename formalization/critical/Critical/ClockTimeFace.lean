import Critical.ClockTrimBudget
import Critical.JointOffMesh
import Critical.RollingFirst
import Critical.PairPrefixClock

/-! The two entrance lengths are comparable. The common time
−M/100 lies behind the retained cutoff if the chosen arc covers −M/400. -/
noncomputable section
namespace Critical.Seed.Mesh
open Filter Set
open scoped Topology
set_option maxHeartbeats 320000

variable {β N M L Q τ : ℝ} {s : Setup β}

theorem log_rise_le (r : Mesh s L τ) {j : ℕ} (hj : j < r.k) :
    r.logPoint (j+1) ≤ r.logPoint j+1 := by
  have hp := Real.sqrt_pos.mpr (r.pos j)
  have he := (Shield.Alarm.OffBall.Collar.radius_bounds r j hj).1.trans
    (mul_le_mul_of_nonneg_right (Shield.Alarm.OffBall.Collar.ratio_small _) hp.le)
  have hh := Real.log_le_log (Real.sqrt_pos.mpr (r.pos (j+1))) he
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  rw [logPoint,min_eq_left hj,logPoint,min_eq_left hj.le]
  linarith only [hh,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem timed_face (r : Mesh s L τ) (hβ : β ≤ 1/100000000)
    (hn : 1024 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N) (hq : L ≤ Q) (hQ : Q ≤ 2*L)
    (hm : M ≤ N) (hM : N ≤ 2*M) (hx : r.logPoint 0 ≤ -L)
    (he : r.logPoint r.k = -β*L) :
    ∃ j < r.k, -M/400 ≤ r.logPoint (j+1) ∧ r.logPoint (j+1) ≤ -β*Q := by
  have hy : -M/400+1 ≤ -β*Q := by
    linarith only [mul_le_mul_of_nonneg_right hβ
      (by linarith only [hn,hl,hq] : 0 ≤ Q),hn,hM,hu,hQ]
  have hy' : -M/400 < r.logPoint r.k := by
    rw [he]
    linarith only [hy,mul_le_mul_of_nonneg_left hq s.beta.le]
  obtain ⟨hb,ha⟩ := r.first_spec (x:=-M/400)
    (hx.trans (by linarith only [hm,hn,hl])) hy'.le
  have hi := lt_of_le_of_ne hb (fun he => by
    rw [he] at ha
    exact (not_le_of_gt hy') ha.1)
  exact ⟨_,hi,ha.2,(r.log_rise_le hi).trans (by linarith only [ha.1,hy])⟩

theorem log_clearance :
    ∀ᶠ N in atTop, ∀ {L M : ℝ}, N ≤ L → L ≤ 2*N → N ≤ 2*M →
      20*Real.log L ≤ M/400 := by
  have h := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/64000)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1:ℝ)] with N ht hn
  intro L M hl hu hm
  have hh := hT L (ht.trans hl)
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (hn.trans hl)),
    abs_of_pos (zero_lt_one.trans_le (hn.trans hl))] at hh
  linarith only [hh,hu,hm,hl,hn]

end Critical.Seed.Mesh
