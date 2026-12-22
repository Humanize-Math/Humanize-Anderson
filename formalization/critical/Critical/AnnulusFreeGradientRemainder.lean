import Critical.AnnulusFreeGradientSchur

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradRemainderFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}


local instance gradRemainderHaar : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem pulse_add (U V : C(UnitTorus,ℝ)) :
    energy (U+V) ≤ energy U + energy V := by
  simpa only [restricted_all] using restricted_add Set.univ U V

theorem gradient_schur (hk : 0 < κ) (hr : 0 < r)
    {D T : ℝ} (hD : 0 ≤ D) (hT : 0 ≤ T) (Q U : C(UnitTorus,ℝ))
    (hu : ∀ x, |U x| ≤ D * weightedEnergy κ r x Q + T) :
    energy U ≤ D * Real.sqrt (decayVolume hk) * r^2 * energy Q + T := by
  let P : C(UnitTorus,ℝ) := ⟨fun x => max 0 (|U x|-T),by fun_prop⟩
  let F : C(UnitTorus,ℝ) := ⟨fun x => min T |U x|,by fun_prop⟩
  have hp (x : UnitTorus) (_ : x ∈ Set.univ) : |P x| ≤ D * weightedEnergy κ r x Q := by
    change |max 0 (|U x|-T)| ≤ _
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (mul_nonneg hD (bill_nn _ _ _ _)) (sub_le_iff_le_add.mpr (hu x))
  have hs := localized_energy hk hr MeasurableSet.univ MeasurableSet.univ
    (fun _ _ y hy => (hy (Set.mem_univ y)).elim) (le_refl 0) hD Q P hp
  rw [zero_mul,add_zero,restricted_all,restricted_all] at hs
  have hf : energy F ≤ T := by
    apply le_of_sq_le_sq _ hT
    rw [energy_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (T^2)) ?_).trans_eq ?_
    · filter_upwards with x
      exact pow_le_pow_left₀ (le_min hT (abs_nonneg (U x))) (min_le_left _ _) 2
    simp
  have he : energy U = energy (P+F) := by
    apply (sq_eq_sq₀ (energy_nn _) (energy_nn _)).mp
    rw [energy_sq,energy_sq]
    apply integral_congr_ae
    filter_upwards with x
    change U x^2 = (max 0 (|U x|-T) + min T |U x|)^2
    rcases le_total |U x| T with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right h,zero_add,sq_abs]
    rw [max_eq_right (sub_nonneg.mpr h),min_eq_left h,sub_add_cancel,sq_abs]
  exact he.trans_le ((pulse_add _ _).trans (add_le_add hs hf))

end Critical.Shield.Spatial.Gate
