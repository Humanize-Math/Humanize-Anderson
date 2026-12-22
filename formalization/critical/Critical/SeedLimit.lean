import Critical.Microscopic

/-!
# Scales of the initial physical sample and of the earlier records

The final dyadic scale is determined by the actual logarithmic cutoff.
The same lower threshold then applies to any suffix of record indices
whose left endpoint tends to infinity.
-/
namespace Critical.Seed
open Filter Topology

theorem limit {u : ℝ} (T : ℝ) :
    ∀ᶠ i in Cutoff.approach u, T ≤ scale i.last ∧ scale i.last ≤ i.length ∧
      i.length ≤ 2*scale i.last ∧ i.strength ≤ 2*Real.pi := by
  have hl := Cutoff.length_tendsto (u := u)
  have he := (Cutoff.tendsto_iff.mp
    (show Tendsto id (Cutoff.approach u) (Cutoff.approach u) from tendsto_id)).2
  filter_upwards [hl.eventually (eventually_ge_atTop (2*T)),
    hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (2*(1-u))),
    he.eventually (le_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with i ht h₁ h₂ hi
  obtain ⟨hlow, hhigh⟩ := i.dyadic h₁
  refine ⟨by linarith only [ht,hhigh], hlow, hhigh.le, ?_⟩
  have hy : i.length/2 ≤ i.y := by
    change -1 ≤ Cutoff.error u i at hi
    unfold Cutoff.error at hi
    linarith only [hi,h₂,Real.log_nonneg h₁]
  unfold Cutoff.y at hy
  have hs := (le_div_iff₀ (pow_pos i.coupling_pos 2)).mp hy
  apply (sq_le_sq₀ i.coupling_pos.le (by positivity : 0 ≤ 2 * Real.pi)).mp
  apply le_of_mul_le_mul_left _ i.length_pos
  linarith only [hs]

theorem record_limit {u : ℝ} (T : ℝ) :
    ∀ᶠ j in atTop, ∀ᶠ i in Cutoff.approach u,
      ∀ k ∈ Finset.Ico j i.last, T ≤ scale k := by
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop T)] with j hj
  exact Eventually.of_forall fun _ _ hk => hj.trans (scale_mono (Finset.mem_Ico.mp hk).1)

end Critical.Seed
