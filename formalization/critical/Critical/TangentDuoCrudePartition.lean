import Critical.TangentDuoCrudeSquares
import Critical.AnnulusFreeCrudeCells

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance crudePartitionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Metric Channel Even
namespace Lattice
open scoped Classical
variable {n d : ℕ} {R r : ℝ} {x t : UnitTorus}

open Critical.Shield.Method.Vary.Gauge.Room
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ} {p : ℕ}

theorem crude_partition (hp : p ≠ 0) (hd : 0 < (d:ℝ)) (hR : 1 ≤ R)
    (hr : R ≤ r*d) (b : Seed.Cover r) (j : Fin b.n)
    (t : UnitTorus) {ι : Type*} [Fintype ι] (q : ι → Site d) (hq : Function.Injective q)
    (T : ι → Ω → Directions n) (hB : 0 ≤ B)
    (hT : ∀ i, Bound μ (2*p) (T i) B)
    (hu : ∀ i, ∀ᵐ z ∂μ, ∀ k, Supported (T i z k) (ball (t+center (q i)) (R/d))) :
    Bound μ (2*p) (fun z => crudeCell b j (∑ i, T i z))
      ((2*(2*R)+1)^2 * (5*(r*d))^2 * B) := by
  let J := Finset.univ.filter fun i => dist (b.center j) (t+center (q i)) < (r*d+R)/d
  have hp' := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hr₀ := hR₀.trans_le hr
  have hj : (J.card:ℝ) ≤ (5*(r*d))^4 :=
    (crude_site_count hd (b.center j) t (add_pos hr₀ hR₀) q hq Finset.univ).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [hr,hR]) 4)
  have hc := (Bound.uniform_sum (T:=fun i z => ‖T i z‖^2) hp J
    (fun i _ => crude_square_bound hp (hT i))).scale ((2*(2*R)+1)^4)
  have hme := (crudeCell (n:=n) b j).continuous.comp_aestronglyMeasurable
    (Bound.uniform_sum (T:=T) hp' Finset.univ (fun i _ => hT i)).measured
  refine crude_root_bound hp (by positivity) hme ?_
  refine (hc.mono ?_).major (by simp only [sq]; exact hme.norm.mul hme.norm) ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (2*(2*R)+1)^4 * ((5*(r*d))^4 * B^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (by positivity)
      _ = _ := by ring
  filter_upwards [ae_all_iff.mpr hu] with z hz
  have hcut : crudeCell b j (∑ i, T i z) = crudeCell b j (∑ i ∈ J, T i z) := by
    rw [map_sum,map_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i hi hnot
    apply crudeCell_zero
    intro k
    filter_upwards [hz i k] with y hy hy'
    apply hy
    intro h
    apply hnot
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rw [add_div,mul_div_cancel_right₀ _ hd.ne']
    refine (dist_triangle _ y _).trans_lt (add_lt_add_of_le_of_lt ?_ (mem_ball.mp h))
    rw [dist_comm]
    exact mem_closedBall.mp hy'
  rw [hcut,smul_eq_mul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (crudeCell_norm b j _) 2).trans
    (crude_square hd t hR₀ q hq J (fun i => T i z) (fun i _ => hz i))

end Lattice
end Critical.Tangent.Cylindrical.Local
