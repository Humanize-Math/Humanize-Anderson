import PaperAlignment.VaryCrossLimit

/-!
Select the canonical mass by comparing twice against the same limiting
record. The second displacement is fixed *after* taking the first limit.
Only fixed-displacement tests are needed, without uniformity in the mass.
-/

noncomputable section
open Filter Topology
namespace Critical.Scheme
variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]
variable (S : Scheme I K X) (D : Coordinates K)

theorem Represents.coarse_limit {S : Scheme I K X} (h : S.Approximation)
    {p : ℕ → K} {μ : X} (hp : S.Represents p μ) :
    Tendsto (fun j => S.coarse j (p j)) atTop (𝓝 μ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hp.2,h.small.eventually (gt_mem_nhds hε)] with j hj hj'
  rw [dist_comm]
  exact hj.trans_lt hj'

/-- The array is coherent across adjacent scales: the same cutoff
subsequence is used for every coordinate. -/
theorem cross_shadow (h : S.Approximation)
    {Q : ℕ → ℕ → K} {q : ℕ → K} (hq : Tendsto Q atTop (𝓝 q)) {ν : X}
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist ν (S.coarse j (Q n j)) ≤ e j) :
    Tendsto (fun j => S.coarse j (q j)) atTop (𝓝 ν) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs,he.eventually (gt_mem_nhds hε)] with j hj hj'
  have ht := (h.coarse_cont j).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hq j)
  rw [dist_comm]
  exact (le_of_tendsto (tendsto_const_nhds.dist ht) hj).trans_lt hj'

variable [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]

/-- Comparison with the canonical zero path gives the shift s. On a
further subsequence the canonical path at s differs from the zero path
by precisely s in the limit. The second application of dyadic comparison
therefore has zero limiting shift and identifies the coarse laws. -/
theorem cross_choose {u : ℝ} (h : S.Approximation)
    {i : ℕ → I} (hi : Tendsto i atTop S.cutoff)
    {Z : ℕ → ℕ → K} {ν : X} {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ᶠ j in atTop, ∀ᶠ n in atTop, dist ν (S.coarse j (Z n j)) ≤ e j)
    (ht : ∀ a : ℝ, S.CrossBounds D u (fun n => S.data (i n) a) Z) :
    ∃ (s : ℝ) (ι : ℕ → ℕ), StrictMono ι ∧
      Tendsto (fun n => S.displaced (i (ι n)) s) atTop (𝓝 ν) := by
  obtain ⟨z,τ,hτ,hz⟩ := CompactSpace.tendsto_subseq Z
  have hν := S.cross_shadow h hz he (hs.mono fun _ hj => hτ.tendsto_atTop.eventually hj)
  obtain ⟨p,σ,hσ,hp⟩ := CompactSpace.tendsto_subseq (fun n => S.data (i (τ n)) 0)
  have ht₀ := (hτ.comp hσ).tendsto_atTop
  obtain ⟨μ,hμ,_⟩ := S.law_limit h (hi.comp ht₀) (tendsto_const_nhds (x := (0:ℝ))) hp
  have hcross := S.cross_limit D h ((ht 0).reindex ht₀) hp (hz.comp hσ.tendsto_atTop)
    (hμ.coarse_limit h) hν
  obtain ⟨s,hv,_⟩ := hcross.compare
  obtain ⟨r,φ,hφ,hr⟩ := CompactSpace.tendsto_subseq (fun n => S.data (i (τ (σ n))) s)
  have hι := (hτ.comp hσ).comp hφ
  have hi' := hi.comp hι.tendsto_atTop
  obtain ⟨μ',hμ',hl⟩ := S.law_limit h hi' (tendsto_const_nhds (x := s)) hr
  have hd := S.shift_limit h hi' (tendsto_const_nhds (x := s)) (hp.comp hφ.tendsto_atTop) hr
  have hv' := S.delta_sub hd hv
  rw [sub_self] at hv'
  have hcross' := S.cross_limit D h ((ht s).reindex hι.tendsto_atTop) hr
    (hz.comp (hσ.comp hφ).tendsto_atTop) (hμ'.coarse_limit h) hν
  obtain ⟨v,hv'',hzero⟩ := hcross'.compare
  have heq : μ' = ν := dist_le_zero.mp (by
    linarith only [hzero (tendsto_nhds_unique hv'' hv')])
  rw [heq] at hl
  exact ⟨s,_,hι,hl⟩

end Critical.Scheme
