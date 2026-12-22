import Critical.LinearPath
import Critical.LinearGronwall

/-!
§8. Gronwall across all insertions. Only the sum of the durations
enters the exponential. Each jump and each integral of a remainder
enters the prefactor once, even at an interior observation time.
-/
noncomputable section
namespace Critical.LinearFlow.Path
open Set MeasureTheory
set_option maxHeartbeats 480000
variable (p : Path)

def gain (j : ℕ) := Real.exp (2*p.d*p.B*p.elapsed j)
def base (j : ℕ) := |p.V 0| + |p.e| * p.B^2*p.elapsed j + p.error j
def cap (j : ℕ) := p.gain j * p.base j

theorem duration {j : ℕ} (hj : j ≤ p.n) : 0 ≤ p.elapsed j :=
  sub_nonneg.mpr (p.mono (Nat.zero_le _) hj)

theorem one_gain {j : ℕ} (hj : j ≤ p.n) : 1 ≤ p.gain j := by
  have hd := p.drift
  have hb := p.large
  have ht := p.duration hj
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem cap_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.n) : p.cap i ≤ p.cap j := by
  have ht : p.elapsed i ≤ p.elapsed j := sub_le_sub_right (p.mono h hj) _
  have hd := p.drift
  have hb := p.large
  have ha := p.duration (h.trans hj)
  have he := p.error_nonneg (h.trans hj)
  unfold cap gain base
  have hr := p.error_mono h hj
  gcongr

private theorem prefix_est {j : ℕ} (hj : j < p.n) (hv : |p.V j| ≤ p.cap j)
    {t : ℝ} (ht : t ∈ Icc (p.time j) (p.time (j+1))) :
    |p.v j t| + p.jump j ≤ p.cap (j+1) := by
  have hd := p.drift
  have hb := p.large
  have h₀ := p.one_gain hj.le
  have h₁ := p.one_gain (j := j+1) hj
  have hsub := Icc_subset_Icc (le_refl (p.time j)) ht.2
  have hgr := gronwall ht.1 hd (le_refl |p.e|)
    ((HasDerivAt.continuousOn (p.ordinary j hj)).mono hsub)
    ((p.regular j hj).2.mono hsub)
    (fun s hs => p.variance j hj s (hsub hs))
    (fun s hs => p.tangent j hj s (hsub hs))
  let a := Real.exp (2*p.d*p.B*p.step j)
  let Y := |p.e| * p.B^2*p.step j + p.smooth j
  have ha : 0 < a := Real.exp_pos _
  have hy : 0 ≤ Y := by
    have hh : 0 ≤ p.step j := sub_nonneg.mpr (p.order j hj)
    have hu := p.smooth_nonneg hj
    unfold Y
    positivity
  have hg : a * p.gain j = p.gain (j+1) := by
    unfold a gain elapsed step
    rw [← Real.exp_add]
    congr 1
    ring
  have hjump : 0 ≤ p.jump j := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hbase : p.base (j+1) = p.base j + Y + p.jump j := by
    unfold base Y elapsed step error cost
    rw [Finset.sum_range_succ]
    ring
  have hm : |p.v j t| ≤ a * (|p.V j| + Y) := by
    have ht' : t - p.time j ≤ p.step j := sub_le_sub_right ht.2 _
    have hex : Real.exp (2*p.d*p.B*(t-p.time j)) ≤ a :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht' (by positivity))
    refine hgr.trans ((mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hex (by positivity : 0 ≤ |p.V j| + Y)))
    unfold Y V
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ht' (by positivity))
      (p.partial_error hj ht))
  have hsum : |p.V j| + Y ≤ p.gain j * (p.base j + Y) := by
    rw [mul_add]
    exact add_le_add hv (le_mul_of_one_le_left hy h₀)
  unfold cap
  rw [hbase, mul_add (p.gain (j+1)) (_ + _)]
  refine add_le_add (hm.trans ?_) (le_mul_of_one_le_left hjump h₁)
  exact (mul_le_mul_of_nonneg_left hsum ha.le).trans_eq (by rw [← mul_assoc,hg])

theorem at_switch {j : ℕ} (hj : j ≤ p.n) : |p.V j| ≤ p.cap j := by
  induction j with
  | zero => simp [cap,base,gain,elapsed,error]
  | succ j ih =>
    have hh := p.prefix_est hj (ih (Nat.le_of_succ_le hj))
      (right_mem_Icc.mpr (p.order j hj))
    let t := p.v j (p.time (j+1))
    calc
      _ = |t + (p.V (j+1)-t)| := by congr 1; ring
      _ ≤ |t| + |p.V (j+1)-t| := abs_add_le _ _
      _ ≤ |t| + p.jump j := add_le_add le_rfl (le_add_of_nonneg_left (abs_nonneg _))
      _ ≤ _ := hh

theorem inside {j : ℕ} (hj : j < p.n) {t : ℝ}
    (ht : t ∈ Icc (p.time j) (p.time (j+1))) : |p.v j t| ≤ p.cap p.n := by
  have hn : 0 ≤ p.jump j := add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (le_add_of_nonneg_right hn).trans
    ((p.prefix_est hj (p.at_switch hj.le) ht).trans (p.cap_mono hj le_rfl))

end Critical.LinearFlow.Path
