import PaperAlignment.VaryCrossChoose

/-! Compare a limiting array with a selected origin. Keeping this
origin fixed in two comparisons makes the difference of the shifts
independent of the choice of origin. -/
noncomputable section
open Filter Topology
namespace Critical.Scheme
variable {I K X : Type*} [TopologicalSpace K] [MetricSpace X]
variable (S : Scheme I K X) (D : Coordinates K)
variable [CompactSpace K] [FirstCountableTopology K] [CompleteSpace X]

theorem common_origin {u : ℝ} (h : S.Approximation)
    {i : ℕ → I} (hi : Tendsto i atTop S.cutoff)
    {Z : ℕ → ℕ → K} {ν : X} {p z : ℕ → K}
    (hp : Tendsto (fun n => S.data (i n) 0) atTop (𝓝 p))
    (hz : Tendsto Z atTop (𝓝 z))
    (hν : Tendsto (fun j => S.coarse j (z j)) atTop (𝓝 ν))
    (ht : ∀ a : ℝ, S.CrossBounds D u (fun n => S.data (i n) a) Z) :
    ∃ s : ℝ, Tendsto (S.delta p z) atTop (𝓝 s) ∧
      Tendsto (fun n => S.displaced (i n) s) atTop (𝓝 ν) := by
  obtain ⟨μ,hμ,_⟩ := S.law_limit h hi (tendsto_const_nhds (x := (0:ℝ))) hp
  have hcross := S.cross_limit D h (ht 0) hp hz (hμ.coarse_limit h) hν
  obtain ⟨s,hv,_⟩ := hcross.compare
  refine ⟨s,hv,?_⟩
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨r,ρ,hρ,hr⟩ := CompactSpace.tendsto_subseq (fun n => S.data (i (σ n)) s)
  have he := hσ.comp hρ.tendsto_atTop
  have hi' := hi.comp he
  obtain ⟨μ',hμ',hl⟩ := S.law_limit h hi' (tendsto_const_nhds (x := s)) hr
  have hd := S.shift_limit h hi' (tendsto_const_nhds (x := s)) (hp.comp he) hr
  have hv' := S.delta_sub hd hv
  rw [sub_self] at hv'
  have hcross' := S.cross_limit D h ((ht s).reindex he) hr (hz.comp he) (hμ'.coarse_limit h) hν
  obtain ⟨v,hv'',hzero⟩ := hcross'.compare
  have heq : μ' = ν := dist_le_zero.mp (by
    linarith only [hzero (tendsto_nhds_unique hv'' hv')])
  rw [heq] at hl
  exact ⟨ρ,hl⟩

end Critical.Scheme
