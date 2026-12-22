import Critical.AnnulusFreeMesh
import Critical.AnnulusFreeVarianceLinear

/-! Colour each translated mesh before using the variance bound. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularMeshVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (r : Regions UnitTorus μ) {n b : ℕ}
  {F G : Cell n → Ω → ℝ} {w B C D E T : ℝ}

theorem Regions.mesh_variance (hn : 0 < n) (hb : 2*w ≤ (b:ℝ)/n)
    (hf : Centered μ F B) (hB : 0 ≤ B) (ht : 0 ≤ T)
    (h₂ : ∀ i, eLpNorm (F i) 2 μ ≤ ENNReal.ofReal T) (hd : 0 ≤ D) (he : 0 ≤ E)
    (a : Cell n → ℝ) (x : UnitTorus) (ha : (∑ i, a i^2) ≤ D^2)
    (ha' : (∑ i, |a i|^128) ≤ E^128)
    (hF : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (F i)) :
    eLpNorm (linear Finset.univ a F) 128 μ ≤ ENNReal.ofReal ((colours b)^2*(varianceCost*(B*E + T*D))) := by
  obtain ⟨c,hc⟩ := translated (b:=b) hn
  rw [← colours_eq,Real.sq_sqrt (Nat.cast_nonneg _)]
  let Y := fun e => linear {i ∈ (Finset.univ : Finset (Cell n)) | c i = e} a F
  have heq : linear Finset.univ a F = ∑ e, Y e := by
    funext z
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise Finset.univ c (fun i => a i * F i z)).symm
  rw [heq]
  refine norm_sum Y (fun e => Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (hf.measured i)) ?_
  intro e
  have hs := Finset.filter_subset (fun i => c i = e) (Finset.univ : Finset (Cell n))
  refine one_variance hf hB ht h₂ hd he a
    ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ha)
    ((Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
      pow_nonneg (abs_nonneg (a i)) 128)).trans ha') ?_
  refine r.independent (U:=fun i => closedBall (tile x i.1) w) ?_ (fun _ => hF _)
  intro i j hij
  have he := ((Finset.mem_filter.mp i.property).2).trans
    ((Finset.mem_filter.mp j.property).2).symm
  exact ball_sep (hb.trans_lt (hc x _ _ (fun h => hij (Subtype.ext h)) he))

end Critical.Tangent.FreeSum
