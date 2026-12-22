import Critical.AlarmLocalCloud

/-! All marked products may be evaluated on the same refinement of
the iterated filter. Boundedness yields a weak limit by Riesz duality. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


namespace LocalOrder
variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (l : Ultrafilter ι) (V : ι → EuclideanRealL2 →L[ℝ] H) (u : EuclideanRealL2)
  {C : ℝ} (hC : 0 ≤ C) (hV : ∀ᶠ i in (l:Filter ι), ‖V i‖ ≤ C)

include hC hV in
theorem weak :
    ∃ z : EuclideanRealL2, ∀ k : EuclideanRealL2,
      Tendsto (fun i => ⟪V i k,V i u⟫_ℝ) (l:Filter ι) (𝓝 ⟪k,z⟫_ℝ) := by
  let r := C^2*‖u‖
  let F (k : EuclideanRealL2) (i : ι) := ⟪V i k,V i u⟫_ℝ
  have h (k : EuclideanRealL2) : ∃ t : ℝ, ‖t‖ ≤ r*‖k‖ ∧
      Tendsto (F k) (l:Filter ι) (𝓝 t) := by
    have hu : Metric.closedBall (0:ℝ) (r*‖k‖) ∈ l.map (F k) := by
      change ∀ᶠ i in (l:Filter ι), F k i ∈ Metric.closedBall (0:ℝ) (r*‖k‖)
      filter_upwards [hV] with i hi
      rw [Metric.mem_closedBall,dist_zero_right]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul
        ((V i).le_of_opNorm_le hi k) ((V i).le_of_opNorm_le hi u)
        (norm_nonneg _) (by positivity)).trans_eq ?_)
      unfold r
      ring
    obtain ⟨t,ht,ht'⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hu
    exact ⟨t,by simpa only [Metric.mem_closedBall,dist_zero_right] using ht,ht'⟩
  choose T hT hlim using h
  let A : EuclideanRealL2 →ₗ[ℝ] ℝ := {
    toFun := T
    map_add' := by
      intro k j
      refine tendsto_nhds_unique (hlim _) (((hlim k).add (hlim j)).congr ?_)
      intro i
      simp only [F,map_add,inner_add_left]
    map_smul' := by
      intro a k
      change T (a • k) = a * T k
      refine tendsto_nhds_unique (hlim _) (((hlim k).const_mul a).congr ?_)
      intro i
      simp only [F,map_smul,real_inner_smul_left] }
  let B := A.mkContinuous r hT
  let z := (InnerProductSpace.toDual ℝ EuclideanRealL2).symm B
  refine ⟨z,fun k => ?_⟩
  rw [real_inner_comm,show ⟪z,k⟫_ℝ = B k from InnerProductSpace.toDual_symm_apply]
  exact hlim k

end LocalOrder
end Critical.Shield.Alarm
