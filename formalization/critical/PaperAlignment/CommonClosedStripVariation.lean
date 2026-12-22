import PaperAlignment.RulesVariation

/-! Extend a uniform bound on variation from interior subintervals to closed
trajectories. At both ends it suffices to have relative continuity. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Topology
open scoped ENNReal
set_option maxHeartbeats 550000

variable {a b V : ℝ} {X : Type*} [PseudoMetricSpace X]

theorem closed_strip_variation {g : ℝ → X} (hv : 0 ≤ V)
    (hc : a < b → ContinuousOn g (Icc a b))
    (ht : ∀ {r s : ℝ}, a < r → s < b → r ≤ s →
      eVariationOn g (Icc r s) ≤ ENNReal.ofReal (V*(s-r))) :
    eVariationOn g (Icc a b) ≤ ENNReal.ofReal (V*(b-a)) := by
  by_cases hab : a < b
  · have hc := hc hab
    have hu {r s} (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) (hle : r ≤ s) :
        dist (g s) (g r) ≤ V * dist s r := by
      have hh := (eVariationOn.edist_le g (right_mem_Icc.mpr hle)
        (left_mem_Icc.mpr hle)).trans (ht hr.1 hs.2 hle)
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hv (sub_nonneg.mpr hle))] at hh
      rwa [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
    have hi (r) (hr : r ∈ Ioo a b) (s) (hs : s ∈ Ioo a b) :
        dist (g s) (g r) ≤ V * dist s r := by
      rcases le_total r s with h|h
      · exact hu hr hs h
      rw [dist_comm,dist_comm s]
      exact hu hs hr h
    have hf {t} (ht : t ∈ Icc a b) : t ∈ closure (Ioo a b) := by
      rwa [closure_Ioo hab.ne]
    have hp (s) (hs : s ∈ Icc a b) (r) (hr : r ∈ Icc a b) :
        dist (g s) (g r) ≤ V * dist s r := by
      refine ContinuousWithinAt.closure_le (hf hr)
        (continuousWithinAt_const.dist ((hc r hr).mono Ioo_subset_Icc_self))
        (continuousWithinAt_const.mul (continuousWithinAt_const.dist continuousWithinAt_id)) ?_
      intro t ht
      exact ContinuousWithinAt.closure_le (hf hs)
        (((hc s hs).mono Ioo_subset_Icc_self).dist continuousWithinAt_const)
        (continuousWithinAt_const.mul (continuousWithinAt_id.dist continuousWithinAt_const))
        (hi t ht)
    unfold eVariationOn
    apply iSup_le
    rintro ⟨n,u,hm,hu⟩
    change (∑ i ∈ Finset.range n, edist (g (u (i+1))) (g (u i))) ≤ _
    simp_rw [edist_dist]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i ∈ Finset.range n, V*(u (i+1)-u i) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i)))]
          using hp _ (hu (i+1)) _ (hu i)
      _ = V*(u n-u 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub (hu n).2 (hu 0).1) hv
  · have hs : (Icc a b).Subsingleton := by
      intro x hx y hy
      exact le_antisymm (hx.2.trans ((le_of_not_gt hab).trans hy.1))
        (hy.2.trans ((le_of_not_gt hab).trans hx.1))
    rw [eVariationOn.subsingleton g hs]
    exact bot_le

variable {r : Rules} {N η : ℝ} {n : ℕ} {v : Rules.PaperField r N n η} {γ : ℝ → StripPoint}

theorem strip_time_strict (hd : ∀ t ∈ Icc a b,
    HasDerivWithinAt γ (direction (v.velocity (γ t))) (Icc a b) t) :
    StrictMonoOn (fun t => (γ t).1) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
  · exact fun t ht => (hd t ht).continuousWithinAt.fst
  intro t ht
  have hh : HasDerivAt (fun t => (γ t).1) 1 t :=
    ((hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).fst
  rw [hh.deriv]
  exact zero_lt_one

end Critical.Trajectory
