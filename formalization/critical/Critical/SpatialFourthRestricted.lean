import Critical.SpatialFourthBlock

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthRestrictedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthRestrictedProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
def restricted (U : Set UnitTorus) (Q : C(UnitTorus,ℝ)) :=
  ‖ContinuousMap.toLp 2 ((ν).restrict U) ℝ Q‖

theorem restricted_nn (U : Set UnitTorus) (Q : C(UnitTorus,ℝ)) :
    0 ≤ restricted U Q := norm_nonneg _

theorem restricted_sq (U : Set UnitTorus) (Q : C(UnitTorus,ℝ)) :
    restricted U Q ^2 = ∫ y in U, (Q y)^2 ∂ν := by
  rw [restricted,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ((ν).restrict U) Q] with x hx
  change ⟪(ContinuousMap.toLp 2 ((ν).restrict U) ℝ Q) x,
    (ContinuousMap.toLp 2 ((ν).restrict U) ℝ Q) x⟫_ℝ = _
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem restricted_add (U : Set UnitTorus) (Q P : C(UnitTorus,ℝ)) :
    restricted U (Q + P) ≤ restricted U Q + restricted U P := by
  unfold restricted
  rw [map_add]
  exact norm_add_le _ _

theorem restricted_sum {I : Type*} (U : Set UnitTorus) (Y : Finset I)
    (Q : I → C(UnitTorus,ℝ)) :
    restricted U (∑ i ∈ Y, Q i) ≤ ∑ i ∈ Y, restricted U (Q i) := by
  unfold restricted
  rw [map_sum]
  exact norm_sum_le _ _

theorem restricted_zero (Q : C(UnitTorus,ℝ)) : restricted ∅ Q = 0 := by
  apply sq_eq_zero_iff.mp
  rw [restricted_sq,setIntegral_empty]

theorem restricted_all (Q : C(UnitTorus,ℝ)) : restricted Set.univ Q = energy Q := by
  apply (sq_eq_sq₀ (restricted_nn _ _) (energy_nn _)).mp
  rw [restricted_sq,setIntegral_univ,energy_sq]

theorem restricted_le (U : Set UnitTorus) (Q : C(UnitTorus,ℝ)) : restricted U Q ≤ energy Q := by
  apply (sq_le_sq₀ (restricted_nn _ _) (energy_nn _)).mp
  rw [restricted_sq,energy_sq]
  exact setIntegral_le_integral
    ((Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun _ => sq_nonneg _)

end Gate
end Critical.Shield.Spatial
