import Critical.TransitArcSourceMesh
import Critical.TransitArcBackPeak

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime radius_deriv pos)
open Set Filter Topology
set_option maxHeartbeats 270000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j l : ℕ} {r t y K A : ℝ}


variable {U W : ℕ → ℝ → E} {D G : ℝ → ℝ}

def amplify (K r u : ℝ) := Real.exp (2*K*(u-r))

theorem amplify_pos (K r u : ℝ) : 0 < amplify K r u := Real.exp_pos _

theorem amplify_deriv (h : ∀ u, HasDerivAt D (G u) u) (K r A : ℝ) (u : ℝ) :
    HasDerivAt (fun x => D x + A/2*amplify K r x) (G u + K*(A*amplify K r u)) u := by
  refine (h u).add ?_
  have hd := (((hasDerivAt_id' u).sub_const r).const_mul (2*K)).exp.const_mul (A/2)
  exact hd.congr_deriv (by unfold amplify; ring)

theorem gain_peak (K : ℝ) (L : E) (hi : r ∈ Icc (tick i) (tick (i+1))) (hij : i ≤ j) (hr : r ≤ y)
    (hd : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u)) :
    ∃ (l : ℕ) (t : ℝ), l ∈ Icc i j ∧ t ∈ Icc (tick l) (tick (l+1)) ∧ t ∈ Icc r y ∧
      Each tick i j r y (fun n u => ‖Y n u - L‖ / amplify K r u ≤ ‖Y l t - L‖ / amplify K r t) := by
  let V (n : ℕ) (u : ℝ) := ‖Y n u - L‖ / amplify K r u
  let D (n : ℕ) := Icc (tick n) (tick (n+1)) ∩ Icc r y
  let S := ⋃ n ∈ Icc i j, V n '' D n
  have hc : IsCompact S := by
    refine (Set.finite_Icc i j).isCompact_biUnion fun n hn =>
      (isCompact_Icc.inter_right isClosed_Icc).image_of_continuousOn ?_
    intro u hu
    have ha : Continuous (amplify K r) := by unfold amplify; fun_prop
    exact (((hd n hn u hu.1 hu.2).continuousAt.sub continuousAt_const).norm.div
      ha.continuousAt (amplify_pos _ _ _).ne').continuousWithinAt
  have hs : S.Nonempty :=
    ⟨V i r,Set.mem_iUnion₂.mpr ⟨i,⟨le_rfl,hij⟩,r,⟨hi,left_mem_Icc.mpr hr⟩,rfl⟩⟩
  obtain ⟨x,hx,hb⟩ := hc.exists_isMaxOn hs (continuousOn_id : ContinuousOn id S)
  obtain ⟨l,hl,t,ht,rfl⟩ := Set.mem_iUnion₂.mp hx
  refine ⟨l,t,hl,ht.1,ht.2,?_⟩
  intro n hn u hu h
  exact hb (show V n u ∈ S from Set.mem_iUnion₂.mpr ⟨n,hn,u,⟨hu,h⟩,rfl⟩)

omit [NormedSpace ℝ E] in
theorem jumps_prefix (tick : ℕ → ℝ) (Y : ℕ → ℝ → E) (i : ℕ) (hl : l ≤ j) :
    jumps tick Y i l ≤ jumps tick Y i j := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1,(Finset.mem_Ico.mp hn).2.trans_le hl⟩

end Critical.Tangent.Cubic.Feed
