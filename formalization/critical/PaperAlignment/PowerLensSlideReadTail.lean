import PaperAlignment.PowerLensSlideReadCost
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Decay Filter Set Topology
open scoped ENNReal FixedMass InnerProductSpace
local instance lensSlideReadTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance lensSlideReadTailProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {x : UnitTorus} {R r E C γ : ℝ} {f : UnitTorusL2}

open private of_outer from Critical.AlarmTail
theorem beam_integral_tail (hr : 0 < r) (hc : 0 ≤ C) (hγ : 0 < γ)
    (h : ∀ R : ℝ, 0 ≤ R → Close f x (R*r) (C*Real.exp (-(γ*R))))
    (hR : 0 ≤ R) :
    (∫ y in (testing (R*r) x)ᶜ, ‖f y‖) ≤
      r^2*(C*Real.exp (-(γ/2*R)))*Mass.packing (γ/2) := by
  let S := (testing (R*r) x)ᶜ
  have hs : MeasurableSet S := measurableSet_closedBall.compl
  let u := restrictedTorusL2 S hs f
  have hu : ⇑u =ᵐ[volume] S.indicator f := MemLp.coeFn_toLp _
  have he : (∫ y in S, ‖f y‖) = ∫ y, ‖u y‖ := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    by_cases hz : y ∈ S <;> simp [hy,hz]
  rw [he]
  refine beam_integral_price (x:=x) hr (by positivity) (half_pos hγ) ?_
  intro D hD
  obtain ⟨g,hg,_,he⟩ := h (max R D) (hR.trans (le_max_left _ _))
  apply of_outer
  let T := (testing (D*r) x)ᶜ
  have ht : MeasurableSet T := measurableSet_closedBall.compl
  have hv : ⇑(restrictedTorusL2 T ht u) =ᵐ[volume] T.indicator u := MemLp.coeFn_toLp _
  refine le_trans (b := ‖f-g‖) ?_ (he.trans ?_)
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg,hu,hv,Lp.coeFn_sub f g] with y h₁ h₂ h₃ h₄
    rw [h₃,h₄,Pi.sub_apply]
    by_cases hm : y ∈ T
    · rw [indicator_of_mem hm,h₂]
      by_cases hn : y ∈ S
      · have ho : y ∉ testing (max R D*r) x := by
          rcases le_total R D with h|h
          · rw [max_eq_right h]
            exact hm
          · rw [max_eq_left h]
            exact hn
        rw [indicator_of_mem hn,h₁ ho,sub_zero]
      rw [indicator_of_not_mem hn,norm_zero]
      exact norm_nonneg _
    rw [indicator_of_not_mem hm,norm_zero]
    exact norm_nonneg _
  · rw [mul_assoc,←Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc
    linarith only [mul_le_mul_of_nonneg_left (le_max_left R D) hγ.le,
      mul_le_mul_of_nonneg_left (le_max_right R D) hγ.le]

end Critical.Shield.Alarm
end

