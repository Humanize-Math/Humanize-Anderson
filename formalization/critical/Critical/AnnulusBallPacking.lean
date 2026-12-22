import Critical.AnnulusPattern
import Critical.SeedPacking

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularBallPackingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric



open Channel
variable {n : ℕ}





namespace Lattice

variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

private theorem divided_ne {d : ℕ} (a b : Fin d) (h : a ≠ b) (z : ℤ) :
    1 ≤ |(a.val:ℤ)-b.val-z*d| := by
  have hh : (a.val:ℤ) ≠ b.val := by exact_mod_cast (Fin.val_ne_of_ne h)
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have hu : z*d ≤ -(d:ℤ) := by
      simpa using Int.mul_le_mul_of_nonneg_right (by omega : z ≤ -1) (Int.natCast_nonneg d)
    exact le_trans (by omega) (le_abs_self _)
  · subst z
    rw [zero_mul,sub_zero]
    rcases lt_or_gt_of_ne hh with h'|h'
    · exact le_trans (by omega) (neg_le_abs _)
    · exact le_trans (by omega) (le_abs_self _)
  have hu : (d:ℤ) ≤ z*d := by
    simpa using Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ z) (Int.natCast_nonneg d)
  exact le_trans (by omega) (neg_le_abs _)

theorem site_separated {d : ℕ} (hd : 0 < (d:ℝ)) {i j : Site d} (h : i ≠ j) :
    (d:ℝ)⁻¹ ≤ dist (center i) (center j) := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (dist_le_pi_dist (center i) (center j) k)
  change _ ≤ dist (((i k).val/(d:ℝ):ℝ) : AddCircle (1:ℝ)) (((j k).val/(d:ℝ):ℝ) : AddCircle (1:ℝ))
  rw [dist_eq_norm,← QuotientAddGroup.mk_sub,AddCircle.norm_eq,inv_one,one_mul,mul_one]
  generalize round (_:ℝ) = z
  rw [← sub_div,div_sub' hd.ne',abs_div,abs_of_pos hd,← one_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [mul_comm (d:ℝ)]
  exact_mod_cast divided_ne _ _ hk z

local instance packVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem site_count {d : ℕ} (hd : 0 < (d:ℝ)) (x t : UnitTorus)
    {r : ℝ} (hr : 0 < r) :
    ((Finset.univ.filter fun i : Site d => dist x (t+center i) < r/d).card:ℝ)
      ≤ (2*r+1)^4 := by
  let w := (d:ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr hd
  have hu : w ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.cast_pos.mp hd)
  let s := Finset.univ.filter (fun i : Site d => dist x (t+center i) < r/d)
  have hp : (s : Set (Site d)).PairwiseDisjoint (fun i => ball (t+center i) (w/2)) := by
    intro i _ j _ hij
    apply ball_disjoint_ball
    rw [add_halves,dist_add_left]
    exact site_separated hd hij
  have hs : (⋃ i ∈ s, ball (t+center i) (w/2)) ⊆ ball x (r*w+w/2) := by
    refine iUnion₂_subset fun i hi y hy => ?_
    have hi' : dist x (t+center i) < r*w := (Finset.mem_filter.mp hi).2.trans_eq
      (div_eq_mul_inv _ _)
    rw [mem_ball,dist_comm]
    exact (dist_triangle x (t+center i) y).trans_lt
      (add_lt_add hi' (by rw [dist_comm]; exact hy))
  have hb := (measureReal_mono (μ:=(volume : Measure UnitTorus)) hs).trans
    (Seed.ball_upper x (by positivity))
  rw [measureReal_biUnion_finset hp (fun _ _ => measurableSet_ball)] at hb
  simp only [Seed.ball_small _ (half_pos hw) (show w/2 ≤ 1/2 by linarith only [hu]),
    Finset.sum_const,nsmul_eq_mul] at hb
  rw [show 2*(r*w+w/2) = (2*r+1)*w by ring,show 2*(w/2) = w by ring,mul_pow] at hb
  exact le_of_mul_le_mul_right hb (pow_pos hw 4)


open scoped Classical
variable {K L : ℕ} {A R : ℝ} {m : Fin K → ℕ}

def hits (m : Fin K → ℕ) (L : ℕ) (x t : UnitTorus) (r : ℝ) :=
  (edges m L).filter (fun p => dist x (place p.1 t) < r/m p.1.1.1)

theorem hit_count (h : Prepared m L A R) (x t : UnitTorus) {r : ℝ} (hr : 0 < r) :
    ((hits m L x t r).card:ℝ) ≤ K * ((2*r+1)^4*((2:ℝ)*L)^4) := by
  let s := fun i : Fin K => Finset.univ.filter fun a : Site (m i) => dist x (t+center a) < r/m i
  let d : Finset (Edge m L) :=
    Finset.univ.sigma fun i => (s i) ×ˢ (Finset.univ : Finset (Step L))
  have hs : hits m L x t r ⊆ d.image (fun i => ((i,false),(i,true))) := by
    intro p hp
    obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨i,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,Finset.mem_univ _⟩⟩,rfl⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)).trans ?_
  simp only [d,Finset.card_sigma,Finset.card_product,Finset.card_univ,step_card]
  push_cast
  refine (Finset.sum_le_card_nsmul _ _ ((2*r+1)^4*((2:ℝ)*L)^4) (fun i _ =>
    mul_le_mul_of_nonneg_right (site_count (h.positive i) x t hr) (by positivity))).trans_eq ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]

end Lattice
end Critical.Tangent.Cylindrical.Local

