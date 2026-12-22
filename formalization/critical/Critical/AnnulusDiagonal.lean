import Critical.AnnulusExtension

noncomputable section
namespace Critical.Tangent.Cylindrical
open TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal
set_option maxHeartbeats 230000


variable {F : Type*} [MetricSpace F] [Nonempty F] [TopologicalSpace.SeparableSpace F]

private def cell (G : ℝ → ℝ → F) (z : F) (r ε : ℝ) :=
  {s | ∀ t : ℝ, dist t s < r → t ≠ s →
    dist (G s t) z < ε ∧ ε < dist (G t s) z}

omit [Nonempty F] [TopologicalSpace.SeparableSpace F] in
private theorem count_cell (G : ℝ → ℝ → F) (z : F) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    (cell G z r ε).Countable := by
  let S := cell G z r ε
  have hh (s) (hs : s ∈ S) : ({s} : Set ℝ) ∈ 𝓝[S] s := by
    change ∀ᶠ t in 𝓝[S] s, t = s
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hr)] with t ht he
    by_contra hn
    exact (not_lt.mpr (hs t he hn).2.le) (ht s (by rwa [dist_comm]) (Ne.symm hn)).1
  obtain ⟨T,_,hc,he⟩ := TopologicalSpace.countable_cover_nhdsWithin (f:=fun s => {s}) hh
  exact hc.mono fun s hs => by simpa using he hs

/-- At almost every point on the diagonal, the two transverse limits
agree whenever both exist. For fixed disjoint target balls and a common
radius, two distinct exceptional points cannot be near each other. -/
theorem diagonal (G : ℝ → ℝ → F) : ∀ᵐ s : ℝ, ∀ {a b : F},
    Tendsto (fun t => G s t) (𝓝[≠] s) (𝓝 a) →
    Tendsto (fun t => G t s) (𝓝[≠] s) (𝓝 b) → a = b := by
  classical
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  let S := ⋃ i : ℕ, ⋃ j : ℕ, ⋃ n : ℕ, cell G (denseSeq F i) (r j) (r n)
  have hs : S.Countable := countable_iUnion fun i => countable_iUnion fun j =>
    countable_iUnion fun n => count_cell G _ (hr _) _
  filter_upwards [ae_iff.mpr (show (volume : Measure ℝ) {s | ¬ s ∉ S} = 0 by
    simpa using hs.measure_zero (volume : Measure ℝ))] with s h
  intro a b ha hb
  by_contra hn
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos (dist_pos.mpr hn))
  change r n < dist a b / 2 at hn
  obtain ⟨i,hi⟩ := (denseRange_denseSeq F).exists_dist_lt a (hr n)
  have hk : r n < dist b (denseSeq F i) := by
    linarith only [dist_triangle_right a b (denseSeq F i),hi,hn]
  have hu := (ha.dist (tendsto_const_nhds (x:=denseSeq F i))).eventually (gt_mem_nhds hi)
  have hv := (hb.dist (tendsto_const_nhds (x:=denseSeq F i))).eventually (lt_mem_nhds hk)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hu.and hv))
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hδ
  apply h
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨n,
    fun t ht he => hd (lt_trans ht hj) he⟩⟩⟩

end Critical.Tangent.Cylindrical
