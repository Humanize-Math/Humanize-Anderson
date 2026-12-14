import FixedMass.RareTightHeatProfiles
import FixedMass.RareFreeOperatorLimits

/-! Strong limits of the physical free cutoff and correction applied to
tight weakly convergent rare profiles. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem tendsto_rareCenteredCompensatedHeat_of_tight_weak
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t α : ℝ} (ht : 0 < t)
    (hα : α < 1) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s n) hα (hs₀ n)) (u n))
      atTop (𝓝 (rareEuclideanHeat (mul_pos (sub_pos.mpr hα) ht) f)) := by
  let q (n : ℕ) := (1-α)*s n
  have hq : Tendsto q atTop (𝓝 ((1-α)*t)) := hs.const_mul (1-α)
  have hq₀ (n : ℕ) : 0 < q n := mul_pos (sub_pos.mpr hα) (hs₀ n)
  have h := tendsto_rareCenteredHeat_strong_of_tight_weak L q hL₀ hq₀ (mul_pos (sub_pos.mpr hα) ht)
    hL hq u f hB hU hWeak hTight
  have hc : Tendsto (fun n => Real.exp (-(s n*m n))) atTop (𝓝 1) := by
    simpa only [mul_zero,neg_zero,Real.exp_zero,Function.comp_def] using
      (Real.continuous_exp.tendsto (-(t*0))).comp (hs.mul hm).neg
  have H := hc.smul h
  simp only [one_smul] at H
  refine H.congr' (.of_forall fun n => ?_)
  letI : Fact (0 < L n) := hL₀ n
  change _ = centeredTorusOperator (rareRealOperator (rareTorusCompensatedHeat α (m n) (s n) hα (hs₀ n))) (u n)
  rw [rareTorusCompensatedHeat,show (Real.exp (-(s n*m n)) : ℂ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le =
    (Real.exp (-(s n*m n)) : ℝ) • torusFourierHeat (L := L n) (q n) (hq₀ n).le from rfl,
    map_smul,centeredTorusOperator_real_smul,rareRealOperator_torusFourierHeat]

/-- The two actual operators share the tight weak-to-strong property
with positive-time Gaussian convolution. The limit operators are obtained
from their exact continuous profiles of the free Euclidean heat multiplier. -/
theorem exists_rareEuclideanFreeOperators_with_norm_of_tight_weak {t : ℝ} (ht : 0 < t) :
    ∃ G C : EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      ‖G‖ ≤ t ∧ ‖C‖ ≤ t⁻¹ ∧
      ∀ (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n) (hs₀ : ∀ n, 0 < s n),
        Tendsto L atTop atTop → Tendsto m atTop (𝓝 0) → Tendsto s atTop (𝓝 t) →
        ∀ (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) (B : ℝ),
          0 ≤ B → (∀ n, ‖u n‖ ≤ B) →
          (∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ)) →
          (∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
            (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) →
          Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
            (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (u n)) atTop (𝓝 (G f)) ∧
          Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
            (@rareTorusCorrection (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (u n)) atTop (𝓝 (C f)) := by
  obtain ⟨G,hGN,hG⟩ := exists_rareEuclideanHeatProfile rareCutoffGreenContinuous ht
  obtain ⟨C,hCN,hC⟩ := exists_rareEuclideanHeatProfile rareFreeCorrectionContinuous ht
  have hG₀ : rareCutoffGreenContinuous ⟨0,le_rfl,zero_le_one⟩ = 0 := by
    change rareCutoffGreenProfile 0 = 0
    norm_num [rareCutoffGreenProfile,rareHeatLogRatio]
  have hC₀ : rareFreeCorrectionContinuous ⟨0,le_rfl,zero_le_one⟩ = 0 := by
    change rareFreeCorrectionProfile 0 = 0
    simp [rareFreeCorrectionProfile]
  have hGB : ‖t • G‖ ≤ t := by
    apply ContinuousLinearMap.opNorm_le_bound _ ht.le
    intro f
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left ((G.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (hGN.trans rareCutoffGreenContinuous_norm_le) (norm_nonneg _)).trans_eq (one_mul _))) ht.le
  have hCB : ‖t⁻¹ • C‖ ≤ t⁻¹ := by
    have h := inv_nonneg.mpr ht.le
    apply ContinuousLinearMap.opNorm_le_bound _ h
    intro f
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_left ((C.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (hCN.trans rareFreeCorrectionContinuous_norm_le) (norm_nonneg _)).trans_eq (one_mul _))) h
  refine ⟨t • G,t⁻¹ • C,hGB,hCB,fun L m s hL₀ hm₀ hs₀ hL hm hs u f B hB hU hWeak hTight => ⟨?_,?_⟩⟩
  · have h := tendsto_rareCenteredHeatProfile_of_tight_weak rareCutoffGreenContinuous hG₀ L m s hL₀
      (fun n => (hm₀ n).le) hs₀ ht hL hm hs G f
      (hG L m s hL₀ (fun n => (hm₀ n).le) hs₀ hL hm hs f) u hB hU hWeak hTight
    refine (hs.smul h).congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change (s n) • rareCenteredRealize (rareTorusHeatProfile (L := L n) rareCutoffGreenContinuous
      (m n) (s n) (hm₀ n).le (hs₀ n).le) (u n) =
      rareCenteredRealize (rareTorusCutoffGreen (L n) (m n) (s n) (hm₀ n) (hs₀ n)) (u n)
    rw [rareTorusCutoffGreen_eq_profile,show ((s n : ℝ) : ℂ) • rareTorusHeatProfile (L := L n)
      rareCutoffGreenContinuous (m n) (s n) (hm₀ n).le (hs₀ n).le =
      (s n) • rareTorusHeatProfile (L := L n) rareCutoffGreenContinuous (m n) (s n) (hm₀ n).le (hs₀ n).le from rfl,
      map_smul,ContinuousLinearMap.smul_apply]
  · have h := tendsto_rareCenteredHeatProfile_of_tight_weak rareFreeCorrectionContinuous hC₀ L m s hL₀
      (fun n => (hm₀ n).le) hs₀ ht hL hm hs C f
      (hC L m s hL₀ (fun n => (hm₀ n).le) hs₀ hL hm hs f) u hB hU hWeak hTight
    refine ((hs.inv₀ ht.ne').smul h).congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change (s n)⁻¹ • rareCenteredRealize (rareTorusHeatProfile (L := L n) rareFreeCorrectionContinuous
      (m n) (s n) (hm₀ n).le (hs₀ n).le) (u n) =
      rareCenteredRealize (rareTorusCorrection (L n) (m n) (s n) (hm₀ n) (hs₀ n)) (u n)
    rw [rareTorusCorrection_eq_profile,map_smul,ContinuousLinearMap.smul_apply]

theorem exists_rareEuclideanFreeOperators_of_tight_weak {t : ℝ} (ht : 0 < t) :
    ∃ G C : EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      ∀ (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n) (hs₀ : ∀ n, 0 < s n),
        Tendsto L atTop atTop → Tendsto m atTop (𝓝 0) → Tendsto s atTop (𝓝 t) →
        ∀ (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) (B : ℝ),
          0 ≤ B → (∀ n, ‖u n‖ ≤ B) →
          (∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ)) →
          (∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
            (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) →
          Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
            (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (u n)) atTop (𝓝 (G f)) ∧
          Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
            (@rareTorusCorrection (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) (u n)) atTop (𝓝 (C f)) := by
  obtain ⟨G,C,_,_,h⟩ := exists_rareEuclideanFreeOperators_with_norm_of_tight_weak ht
  exact ⟨G,C,h⟩

end FixedMass
