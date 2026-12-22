import Critical.AlarmPlateLipschitz

/-! Simultaneous selection of countably many rescaled spatial
decisions. A fixed index needs only a fixed Lipschitz bound. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D Filter
open scoped NNReal Topology
set_option maxHeartbeats 960000

private theorem extend_dense {S : ℕ → Coordinates 4 → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ n x y, dist (S n x) (S n y) ≤ K * dist x y)
    (hd : ∀ j, CauchySeq (fun n => S n (TopologicalSpace.denseSeq (Coordinates 4) j))) :
    ∃ T : Coordinates 4 → ℝ, Continuous T ∧ ∀ x, Tendsto (fun n => S n x) atTop (𝓝 (T x)) := by
  let e := TopologicalSpace.denseSeq (Coordinates 4)
  have hc (x : Coordinates 4) : CauchySeq (fun n => S n x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hp : 0 < K+1 := by positivity
    obtain ⟨j,hj⟩ := (TopologicalSpace.denseRange_denseSeq (Coordinates 4)).exists_dist_lt
      x (show 0 < (ε/3)/(K+1) by positivity)
    have h₀ : K * dist x (e j) < ε/3 := by
      refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hp).mp hj)
      nlinarith only [dist_nonneg (x:=x) (y:=e j)]
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hd j) (ε/3) (by positivity)
    refine ⟨N,?_⟩
    intro m hm n hn
    have hu := (hl m x (e j)).trans_lt h₀
    have hv := (hl n x (e j)).trans_lt h₀
    have hw : dist (S m (e j)) (S n (e j)) < ε/3 := hN m hm n hn
    have h := dist_triangle (S m x) (S m (e j)) (S n x)
    have h' := dist_triangle (S m (e j)) (S n (e j)) (S n x)
    rw [dist_comm (S n (e j)) (S n x)] at h'
    linarith only [hu,hv,hw,h,h']
  choose T hT using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨T,?_,hT⟩
  have hh : LipschitzWith (⟨K,hK⟩ : ℝ≥0) T := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    exact le_of_tendsto' ((hT x).dist (hT y)) (fun n => hl n x y)
  exact hh.continuous

theorem select_decisions {S : ℕ → ℕ → Coordinates 4 → ℝ} {r : ℕ → ℕ → ℝ}
    (hs : ∀ n i x, S n i x ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ i, ∃ K : ℝ, 0 ≤ K ∧ ∀ n x y, |S n i x-S n i y| ≤ K * dist x y)
    (hr : ∀ i, ∃ M : ℝ, ∀ n, r n i ∈ Set.Icc (0:ℝ) M) :
    ∃ (ρ : ℕ → ℕ) (g : ℕ → Coordinates 4 → ℝ) (u : ℕ → ℝ), StrictMono ρ ∧
      (∀ i, Continuous (g i)) ∧ (∀ i x, Tendsto (fun n => S (ρ n) i x) atTop (𝓝 (g i x))) ∧
      (∀ i, Tendsto (fun n => r (ρ n) i) atTop (𝓝 (u i))) := by
  choose M hM using hr
  let e := TopologicalSpace.denseSeq (Coordinates 4)
  let v (n : ℕ) : (ℕ × ℕ → Set.Icc (0:ℝ) 1) × (∀ i, Set.Icc (0:ℝ) (M i)) :=
    (fun p => ⟨S n p.1 (e p.2),hs n p.1 _⟩,fun i => ⟨r n i,hM i n⟩)
  obtain ⟨z,ρ,hρ,h⟩ := CompactSpace.tendsto_subseq v
  have hd (i j : ℕ) : CauchySeq (fun n => S (ρ n) i (e j)) := by
    have ht : Tendsto (fun n => S (ρ n) i (e j)) atTop (𝓝 (z.1 (i,j)).val) :=
      continuous_subtype_val.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp (continuous_fst.continuousAt.tendsto.comp h) (i,j))
    exact ht.cauchySeq
  have hh (i : ℕ) : ∃ T : Coordinates 4 → ℝ, Continuous T ∧
      ∀ x, Tendsto (fun n => S (ρ n) i x) atTop (𝓝 (T x)) := by
    obtain ⟨K,hK,hKi⟩ := hl i
    refine extend_dense (S:=fun n => S (ρ n) i) hK ?_ (hd i)
    intro n x y
    rw [Real.dist_eq]
    exact hKi (ρ n) x y
  choose g hg hg' using hh
  exact ⟨ρ,g,fun i => (z.2 i).val,hρ,hg,hg',fun i =>
    continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp h) i)⟩

end Critical.Shield.Alarm
