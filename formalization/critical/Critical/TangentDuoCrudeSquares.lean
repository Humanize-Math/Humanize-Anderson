import Critical.AnnulusBallPacking
import Critical.AnnulusEvenPair
import Critical.AnnulusBallFootprint

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance crudeSquaresFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Metric Channel Even
namespace Lattice
open scoped Classical
variable {n d : ℕ} {R r : ℝ} {x t : UnitTorus}

theorem supported_inner_zero {u v : Directions n} {a b : UnitTorus}
    (hu : ∀ i, Supported (u i) (ball a R))
    (hv : ∀ i, Supported (v i) (ball b R))
    (h : 2*R ≤ dist a b) : ⟪u,v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MeasureTheory.L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu i,hv i] with y hy hy'
  rw [Pi.zero_apply]
  by_cases ha : y ∈ ball a R
  · have hb : y ∉ ball b R := by
      intro hb
      have hh := dist_triangle a y b
      rw [dist_comm a y] at hh
      exact (not_lt.mpr h) (hh.trans_lt (by linarith only [mem_ball.mp ha,mem_ball.mp hb]))
    rw [hy' hb,inner_zero_right]
  rw [hy ha,inner_zero_left]

theorem crude_site_count (hd : 0 < (d:ℝ)) (x t : UnitTorus) (hR : 0 < R)
    {ι : Type*} (q : ι → Site d) (hq : Function.Injective q) (I : Finset ι) :
    ((I.filter fun i => dist x (t+center (q i)) < R/d).card:ℝ) ≤ (2*R+1)^4 := by
  let J := I.filter fun i => dist x (t+center (q i)) < R/d
  refine le_trans ?_ (site_count hd x t hR)
  change (J.card:ℝ) ≤ _
  rw [←Finset.card_image_of_injective J hq]
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

theorem crude_square (hd : 0 < (d:ℝ)) (t : UnitTorus) (hR : 0 < R)
    {ι : Type*} (q : ι → Site d) (hq : Function.Injective q) (I : Finset ι)
    (U : ι → Directions n)
    (hu : ∀ i ∈ I, ∀ k, Supported (U i k) (ball (t+center (q i)) (R/d))) :
    ‖∑ i ∈ I, U i‖^2 ≤ (2*(2*R)+1)^4 * ∑ i ∈ I, ‖U i‖^2 := by
  let y (i : ι) := t+center (q i)
  let F (i j : ι) := if dist (y i) (y j) < 2*R/d then ‖U i‖^2 else 0
  have hh (i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      ⟪U i,U j⟫_ℝ ≤ (F i j + F j i)/2 := by
    unfold F
    rw [dist_comm (y j) (y i)]
    by_cases h : dist (y i) (y j) < 2*R/d
    · rw [if_pos h,if_pos h]
      nlinarith only [real_inner_le_norm (U i) (U j),sq_nonneg (‖U i‖-‖U j‖)]
    rw [if_neg h,if_neg h,supported_inner_zero (hu i hi) (hu j hj)
      (by rw [←mul_div_assoc];exact le_of_not_gt h)]
    norm_num
  have hc : ∑ i ∈ I, ∑ j ∈ I, F i j ≤ (2*(2*R)+1)^4 * ∑ i ∈ I, ‖U i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold F
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (crude_site_count hd (y i) t (by positivity) q hq I)
      (sq_nonneg _)
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum]
  refine (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hh i hi))).trans ?_
  simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => F j i)]
  linarith only [hc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Type*} [NormedAddCommGroup H] {X : Ω → H} {B : ℝ} {p : ℕ}

theorem crude_square_bound (hp : p ≠ 0) (hx : Bound μ (2*p) X B) :
    Bound μ p (fun z => ‖X z‖^2) (B^2) := by
  have hp' := mul_ne_zero (by decide : (2:ℕ) ≠ 0) hp
  have hme : AEStronglyMeasurable (fun z => ‖X z‖^2) μ := by
    simp only [sq]
    exact hx.measured.norm.mul hx.measured.norm
  refine Bound.of_moment hp (sq_nonneg _) hme ?_ ?_
  · simpa only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul] using hx.mem.integrable_norm_pow hp'
  simpa only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul] using hx.moment hp'

theorem crude_root_bound (hp : p ≠ 0) (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable X μ) (hx : Bound μ p (fun z => ‖X z‖^2) (B^2)) :
    Bound μ (2*p) X B := by
  refine Bound.of_moment (mul_ne_zero (by decide) hp) hB hm ?_ ?_
  · simpa only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul] using hx.mem.integrable_norm_pow hp
  simpa only [Real.norm_of_nonneg (sq_nonneg _),←pow_mul] using hx.moment hp

end Lattice
end Critical.Tangent.Cylindrical.Local
