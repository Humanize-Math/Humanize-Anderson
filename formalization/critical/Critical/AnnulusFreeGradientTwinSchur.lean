import Critical.AnnulusFreeGradientRemainder

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradTwinLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}


local instance gradTwinLocalHaar : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩


theorem twin_schur (hk : 0 < κ) (hr : 0 < r)
    {D T c : ℝ} {S : Set UnitTorus} (hS : MeasurableSet S) (hc : 0 ≤ c)
    (hD : 0 ≤ D) (hT : 0 ≤ T) (Q W : C(UnitTorus,ℝ))
    (hw : ∀ x ∈ S, c*‖W x‖ ≤ D * weightedEnergy κ r x Q + T) :
    c*restricted S W ≤ D * Real.sqrt (decayVolume hk) * r^2 * energy Q + T := by
  let U := c • W
  have heq : restricted S U = c*restricted S W := by
    unfold restricted U
    rw [map_smul,norm_smul,Real.norm_of_nonneg hc]
  have hu (x : UnitTorus) (hx : x ∈ S) : |U x| ≤ D*weightedEnergy κ r x Q + T := by
    simpa only [U,ContinuousMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hc,Real.norm_eq_abs]
      using hw x hx
  let P : C(UnitTorus,ℝ) := ⟨fun x => max 0 (|U x|-T),by fun_prop⟩
  let F : C(UnitTorus,ℝ) := ⟨fun x => min T |U x|,by fun_prop⟩
  have hp (x : UnitTorus) (hx : x ∈ S) : |P x| ≤ D * weightedEnergy κ r x Q := by
    change |max 0 (|U x|-T)| ≤ _
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (mul_nonneg hD (bill_nn _ _ _ _)) (sub_le_iff_le_add.mpr (hu x hx))
  have hs := localized_energy hk hr hS MeasurableSet.univ
    (fun _ _ y hy => (hy (Set.mem_univ y)).elim) (le_refl 0) hD Q P hp
  rw [zero_mul,add_zero,restricted_all] at hs
  have hf : energy F ≤ T := by
    apply le_of_sq_le_sq _ hT
    rw [energy_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (T^2)) ?_).trans_eq ?_
    · filter_upwards with x
      exact pow_le_pow_left₀ (le_min hT (abs_nonneg (U x))) (min_le_left _ _) 2
    simp
  have he : restricted S U = restricted S (P+F) := by
    apply (sq_eq_sq₀ (restricted_nn _ _) (restricted_nn _ _)).mp
    rw [restricted_sq,restricted_sq]
    apply integral_congr_ae
    filter_upwards with x
    change U x^2 = (max 0 (|U x|-T) + min T |U x|)^2
    rcases le_total |U x| T with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right h,zero_add,sq_abs]
    rw [max_eq_right (sub_nonneg.mpr h),min_eq_left h,sub_add_cancel,sq_abs]
  rw [← heq,he]
  exact (restricted_add _ _ _).trans (add_le_add hs ((restricted_le _ _).trans hf))

end Critical.Shield.Spatial.Gate
