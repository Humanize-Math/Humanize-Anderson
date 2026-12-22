import Critical.TransitArcScalarRun

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open Set Origin
set_option maxHeartbeats 320000

variable {N r t y d C K : ℝ} {tick : ℕ → ℝ} {i j : ℕ} {Y : ℕ → ℝ → ℝ}

def Rising (f : ℝ → ℝ) (u : ℝ) := ∃ v, HasDerivAt f v u ∧ 0 ≤ v

theorem single_rise {f : ℝ → ℝ} (hr : r ≤ t) (hf : ∀ u ∈ Icc r t, Rising f u) :
    f r ≤ f t := by
  have hh (u) (hu : u ∈ interior (Icc r t)) := hf u (interior_subset hu)
  have he := monotoneOn_of_deriv_nonneg (convex_Icc r t)
    (show ContinuousOn f (Icc r t) from fun u hu =>
      (hf u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hh u hu).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hh u hu).choose_spec.1.deriv.symm ▸ (hh u hu).choose_spec.2)
  exact he (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

theorem mesh_rise (hm : Monotone tick)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : t ∈ Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j) (hf : Each tick i j r t (fun n => Rising (Y n)))
    (hjmp : ∀ n ∈ Ico i j, Y n (tick (n+1)) ≤ Y (n+1) (tick (n+1)) + K) :
    Y i r ≤ Y j t + ((j:ℝ)-i)*K := by
  induction j, hn using Nat.le_induction generalizing t with
  | base =>
    rw [sub_self,zero_mul,add_zero]
    exact single_rise hs fun x hx => hf i ⟨le_rfl,le_rfl⟩ x (Icc_subset_Icc hi.1 hj.2 hx) hx
  | succ j h ih =>
    have hr := hi.2.trans (hm (Nat.succ_le_succ h))
    have hu := ih (right_mem_Icc.mpr (hm (Nat.le_succ j))) hr
      (fun l hl x hx hx' => hf l ⟨hl.1,hl.2.trans (Nat.le_succ _)⟩ x hx
        (Icc_subset_Icc le_rfl hj.1 hx'))
      (fun n hn => hjmp n ⟨hn.1,hn.2.trans_le (Nat.le_succ _)⟩)
    have hv (x) (hx : x ∈ Icc (tick (j+1)) t) := hf (j+1) ⟨h.trans (Nat.le_succ _),le_rfl⟩ x
      (Icc_subset_Icc le_rfl hj.2 hx) (Icc_subset_Icc hr le_rfl hx)
    have hw := single_rise hj.1 hv
    rw [Nat.cast_succ]
    linarith only [hu,hw,hjmp j ⟨h,Nat.lt_succ_self j⟩]

def reserve (N r u : ℝ) := ((u-r)/N + 1 - Real.exp (r-u))/root N^4

theorem reserve_deriv (hn : 0 < N) (r u : ℝ) :
    HasDerivAt (reserve N r) (N*residual N r u) u := by
  have h := ((((hasDerivAt_id' u).sub_const r).div_const N).add_const 1).sub
    (((hasDerivAt_id' u).const_sub r).exp)
  refine (h.div_const (root N^4)).congr_deriv ?_
  have h₀ : 0 < root N := Real.rpow_pos_of_pos hn _
  unfold residual
  field_simp
  ring

theorem reserve_end (hn : Wide N) (hr : -3*N ≤ r) (ht : t ≤ 0) :
    reserve N r t ≤ 4/root N^4 := by
  have hp := zero_lt_one.trans_le hn.1
  have he : (t-r)/N ≤ 3 := (div_le_iff₀ hp).mpr (by linarith only [hr,ht])
  exact div_le_div_of_nonneg_right (by linarith only [he,Real.exp_pos (r-t)])
    (by positivity)

theorem reserve_zero (N r : ℝ) : reserve N r r = 0 := by
  simp [reserve]

end Critical.Tangent.Cubic.Feed.Scalar
