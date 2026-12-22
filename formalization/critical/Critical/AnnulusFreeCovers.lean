import Critical.AnnulusFreeRegions

/-! A geometric reduction of the two-colour argument to local noise.
The coarse covering used here is independent of the sampling mesh. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric
open scoped ENNReal

variable {Ω ι κ X τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [PseudoMetricSpace X] {w : ℝ} {K : ℕ}

def tags [Fintype τ] (q : τ → X) (w : ℝ) (x : X) : Finset τ :=
  Finset.univ.filter (fun k => dist x (q k) < 3*w)

theorem tags_far [Fintype τ] (q : τ → X) {x y : X} (h : 6*w ≤ dist x y) :
    Disjoint (tags q w x) (tags q w y) := by
  apply Finset.disjoint_left.mpr
  intro k hk hk'
  have ha := (Finset.mem_filter.mp hk).2
  have hb := (Finset.mem_filter.mp hk').2
  rw [dist_comm y] at hb
  linarith only [h,ha,hb,dist_triangle x (q k) y]

theorem tags_overlap [Fintype τ] {q : τ → X}
    (hn : ∀ z, ∃ k, dist z (q k) ≤ w) (hw : 0 < w)
    {x y : X} (h : Disjoint (tags q w x) (tags q w y)) :
    Disjoint (closedBall x w) (closedBall y w) := by
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  obtain ⟨k,hk⟩ := hn z
  have aux : ∀ u, z ∈ closedBall u w → k ∈ tags q w u := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mem_closedBall,dist_comm] at hu
    linarith only [hw,hu,hk,dist_triangle u z (q k)]
  exact Finset.disjoint_left.mp h (aux x hx) (aux y hy)

theorem ball_sep {x y : X} (h : 2*w < dist x y) :
    Disjoint (closedBall x w) (closedBall y w) := by
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  rw [mem_closedBall,dist_comm] at hx
  rw [mem_closedBall] at hy
  linarith only [h,hx,hy,dist_triangle x z y]

variable [IsProbabilityMeasure μ] (r : Regions X μ)
  {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ}
  {s : Finset ι} {t : Finset κ}

theorem Regions.local_sum (hf : Centered μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (c : ι → α) (x : ι → X) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hF : ∀ i, Measurable[r.info (closedBall (x i) w)] (F i))
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → 2*w < dist (x i) (x j)) :
    eLpNorm (linear s a F) 128 μ ≤ ENNReal.ofReal ((Fintype.card α:ℝ)*(16*B*D)) :=
  r.single_sum hf hb hd a c ha hF fun i hi j hj hn he => ball_sep (hl i hi j hj hn he)

theorem Regions.local_pairs [Fintype τ] (q : τ → X) (hw : 0 < w)
    (hn : ∀ z, ∃ k, dist z (q k) ≤ w) (hk : ∀ z, (tags q w z).card ≤ K)
    (hf : Centered μ F B) (hg : Centered μ G C)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (a : ι → κ → ℝ) (c : ι → α) (d : κ → β) (x : ι → X) (y : κ → X)
    (hF : ∀ i, Measurable[r.info (closedBall (x i) w)] (F i))
    (hG : ∀ j, Measurable[r.info (closedBall (y j) w)] (G j))
    (hl : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → 2*w < dist (x i) (x j))
    (hr : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → d i = d j → 2*w < dist (y i) (y j))
    (ha : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2)
    (he : ∀ i ∈ s, ∀ j ∈ t, a i j ≠ 0 → 6*w ≤ dist (x i) (y j)) :
    eLpNorm (array s t a F G) 128 μ ≤ ENNReal.ofReal
      ((Fintype.card α:ℝ)*((Fintype.card β:ℝ)*(254*B*C*(2^(K+K)*D)))) := by
  exact r.pair_sum (u:=fun i => tags q w (x i)) (v:=fun i => tags q w (y i))
    hf hg hb hc hd a c d hF hG
    (fun i hi j hj hn he => ball_sep (hl i hi j hj hn he))
    (fun i hi j hj hn he => ball_sep (hr i hi j hj hn he))
    (fun i _ => hk (x i)) (fun j _ => hk (y j))
    (fun _ _ _ _ hh => tags_overlap hn hw hh) ha
    (fun i hi j hj ha => tags_far q (he i hi j hj ha))

end Critical.Tangent.FreeSum
