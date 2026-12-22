import Critical.AnnulusFreeTile
import Critical.AnnulusFreeTesting

/-! Exact averaged tiling without a measurable choice of half-open
cells. Both endpoint variables are integrated in the physical torus. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open PAM4D MeasureTheory Metric FixedMass Set
open scoped ENNReal FixedMass
local instance whirlCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance whirlCoverVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 370000
local notation "α" => UnitTorus
local notation "σ" => (volume : Measure UnitTorus)
local notation "π₀" => Measure.prod (σ) (σ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {F : α × α → E} {t : ℝ} (ℓ : ℝ)

def tiles (t ℓ : ℝ) (F : α × α → E) (x : α) : E :=
  ∫ u in patch t ℓ x, F u ∂π₀


variable {n : ℕ} [NeZero n]

theorem tiles_exact (x : α) (hF : Integrable F (π₀)) :
    (∑ i : Cell n, tiles (1/(n:ℝ)) ℓ F (tile x i)) =
      ∫ u in core (1/(n:ℝ)) ℓ, F u ∂π₀ := by
  let t := 1/(n:ℝ)
  let S (i : Cell n) := patch t ℓ (tile x i)
  have he (i : Cell n) :
      tiles t ℓ F (tile x i) = ∫ u, (S i).indicator F u ∂π₀ :=
    (integral_indicator (patch_meas t ℓ _)).symm
  change (∑ i, tiles t ℓ F (tile x i)) = _
  simp_rw [he]
  rw [← integral_finset_sum _ (fun i _ => hF.indicator (patch_meas t ℓ (tile x i))),
    ← integral_indicator (core_meas t ℓ)]
  apply integral_congr_ae
  have ha : ∀ᵐ u : α × α ∂π₀, ∃ i : Cell n, u.1 ∈ ball (tile x i) (t/2) :=
    Measure.quasiMeasurePreserving_fst.ae (cells_ae (n:=n) x)
  filter_upwards [ha] with u hu
  obtain ⟨i,hi⟩ := hu
  rw [Finset.sum_eq_single i]
  · have hh : u ∈ S i ↔ u ∈ core t ℓ := ⟨fun h => h.2, fun h => ⟨hi,h⟩⟩
    change (S i).indicator F u = (core t ℓ).indicator F u
    by_cases hu : u ∈ S i
    · rw [indicator_of_mem hu,indicator_of_mem (hh.mp hu)]
    rw [indicator_of_not_mem hu,indicator_of_not_mem (mt hh.mpr hu)]
  · intro j _ hj
    have hu : u ∉ S j := by
      intro h
      exact Set.disjoint_left.mp (ball_disjoint_ball
        ((le_of_eq (add_halves _)).trans (tile_far x j i hj))) h.1 hi
    exact indicator_of_not_mem hu _
  · simp

theorem moved_cell (F : α × α → E) (x : α) (t : ℝ) :
    tiles t ℓ F x = ∫ u in patch t ℓ 0, F (u + (x,x)) ∂π₀ := by
  unfold tiles
  rw [← integral_indicator (patch_meas _ _ _),← integral_indicator (patch_meas _ _ _)]
  have hm := measurePreserving_add_right (σ) x
  have ha : MeasurePreserving (fun u : α × α => u+(x,x)) (π₀) (π₀) := hm.prod hm
  have he : MeasurableEmbedding (fun u : α × α => u+(x,x)) :=
    ((MeasurableEquiv.addRight x).prodCongr (MeasurableEquiv.addRight x)).measurableEmbedding
  rw [← ha.integral_comp he ((patch t ℓ x).indicator F)]
  apply integral_congr_ae
  filter_upwards with u
  have h : u+(x,x) ∈ patch t ℓ x ↔ u ∈ patch t ℓ 0 := by
    simp only [mem_setOf_eq,patch,Prod.fst_add,Prod.snd_add,
      dist_add_right]
    rw [show dist (u.1+x) x = dist u.1 0 by simp]
  by_cases hu : u ∈ patch t ℓ 0
  · rw [indicator_of_mem (h.mpr hu),indicator_of_mem hu]
  rw [indicator_of_not_mem (mt h.mp hu),indicator_of_not_mem hu]

end Critical.Tangent.FreeSum
