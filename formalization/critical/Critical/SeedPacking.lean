import Critical.SeedVolume
import Critical.SeedCover

/-! Packing and overlap in the actual unit torus. The small balls
are open, so centers at exactly the separation threshold are allowed. -/
noncomputable section
namespace Critical.Seed.Cover
open PAM4D FixedMass MeasureTheory Metric Set
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {w : ℝ} (p : Cover w)

/-- Exact volume occupied by half-width balls around any subset of centers. -/
theorem packed_volume (hw : 0 < w) (hu : w ≤ 1) (s : Finset (Fin p.n)) :
    (volume : Measure UnitTorus).real (⋃ i ∈ s, ball (p.center i) (w/2)) =
      (s.card:ℝ)*w^4 := by
  have hd : (s : Set (Fin p.n)).PairwiseDisjoint (fun i => ball (p.center i) (w/2)) := by
    intro i _ j _ hij
    exact ball_disjoint_ball ((le_of_eq (add_halves w)).trans (p.far i j hij))
  have hr : w/2 ≤ 1/2 := by linarith only [hu]
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)]
  simp only [ball_small _ (half_pos hw) hr,
    Finset.sum_const,nsmul_eq_mul]
  ring

theorem number (hw : 0 < w) (hu : w ≤ 1) : (p.n:ℝ)*w^4 ≤ 1 := by
  have hb := measureReal_mono (μ := (volume : Measure UnitTorus))
    (subset_univ (⋃ i ∈ Finset.univ, ball (p.center i) (w/2)))
  rw [p.packed_volume hw hu,Finset.card_univ,Fintype.card_fin] at hb
  simpa using hb

/-- Count every center whose radius-rw ball covers z by packing its
half-width ball inside the radius-(r+1/2)w ball around z. -/
theorem overlap (hw : 0 < w) (hu : w ≤ 1) {r : ℝ} (hr : 0 < r) (z : UnitTorus) :
    (∑ i, (ball (p.center i) (r*w)).indicator (fun _ => (1:ℝ)) z) ≤ (2*r+1)^4 := by
  classical
  let s := Finset.univ.filter (fun i => z ∈ ball (p.center i) (r*w))
  have hsub : (⋃ i ∈ s, ball (p.center i) (w/2)) ⊆ ball z (r*w+w/2) := by
    refine iUnion₂_subset fun i hi x hx => ?_
    have hi' : dist z (p.center i) < r*w := (Finset.mem_filter.mp hi).2
    rw [mem_ball,dist_comm]
    exact (dist_triangle z (p.center i) x).trans_lt
      (add_lt_add hi' (by rw [dist_comm]; exact hx))
  have hb := (measureReal_mono (μ := (volume : Measure UnitTorus)) hsub).trans
    (ball_upper z (by positivity))
  rw [p.packed_volume hw hu,show 2*(r*w+w/2) = (2*r+1)*w by ring,mul_pow] at hb
  have he : (s.card:ℝ) ≤ (2*r+1)^4 := le_of_mul_le_mul_right hb (pow_pos hw 4)
  simp only [Set.indicator,Finset.sum_boole]
  exact he

end Critical.Seed.Cover

