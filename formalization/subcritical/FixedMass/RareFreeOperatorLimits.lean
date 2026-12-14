import FixedMass.RareHeatProfiles
import FixedMass.RareFreeSymbols

/-! The two physical free cutoff multipliers on expanding tori and their
strong Euclidean limits. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology Polynomial FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {L : ℝ} [Fact (0 < L)]

def rareTorusCutoffGreen (L m t : ℝ) [Fact (0 < L)] (hm : 0 < m) (ht : 0 < t) :
    PhysicalTorusOperator L :=
  torusFourierMultiplier (L := L) (fun k => (cutoffGreenSymbol t (rareMassiveTorusFrequency L m k) : ℂ))
    ht.le (fun k => by
      rw [Complex.norm_real,Real.norm_of_nonneg (cutoffGreenSymbol_pos ht (rareMassiveTorusFrequency_pos hm k)).le]
      exact cutoffGreenSymbol_le_time (rareMassiveTorusFrequency_pos hm k))

theorem rareTorusCutoffGreen_repr {m t : ℝ} (hm : 0 < m) (ht : 0 < t)
    (f : PhysicalTorusL2 L) (k : Grid 4) :
    (torusOperatorFourierBasis L).repr (rareTorusCutoffGreen L m t hm ht f) k =
      (cutoffGreenSymbol t (rareMassiveTorusFrequency L m k) : ℂ) * (torusOperatorFourierBasis L).repr f k :=
  torusFourierMultiplier_repr _ _ _ f k

theorem rareTorusCutoffGreen_rescale (L : ℝ) [Fact (0 < L)] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (f : UnitTorusL2) :
    rareTorusCutoffGreen L (m / L ^ 2) (L ^ 2 * τ)
      (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L))) (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ)
      (rareTorusRescaling L f) = ((L ^ 2 : ℝ) : ℂ) • rareTorusRescaling L (cutoffGreen m τ hm hτ f) := by
  have hL : 0 < L := Fact.out
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [rareTorusCutoffGreen_repr,rareTorusRescaling_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,cutoffGreen_repr,← mul_assoc,← Complex.ofReal_mul]
  rw [rareMassiveTorusFrequency_scale]
  congr 2
  unfold cutoffGreenSymbol freeHeatSymbol
  rw [show -(L ^ 2 * τ) * (massiveFrequency m k / L ^ 2) = -τ * massiveFrequency m k by
    field_simp [hL.ne']
    ring]
  field_simp
  ring

def rareCutoffGreenContinuous : C(RareHeatInterval,ℝ) :=
  ⟨fun p => rareCutoffGreenProfile p,continuousOn_iff_continuous_restrict.mp rareCutoffGreenProfile_continuousOn⟩

def rareFreeCorrectionContinuous : C(RareHeatInterval,ℝ) :=
  ⟨fun p => rareFreeCorrectionProfile p,continuousOn_iff_continuous_restrict.mp rareFreeCorrectionProfile_continuousOn⟩

theorem rareCutoffGreenContinuous_norm_le : ‖rareCutoffGreenContinuous‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro p
  change ‖rareCutoffGreenProfile (p : ℝ)‖ ≤ 1
  have hp := p.2
  rcases eq_or_lt_of_le hp.1 with h₀ | h₀
  · rw [← h₀]
    norm_num [rareCutoffGreenProfile,rareHeatLogRatio]
  rcases eq_or_lt_of_le hp.2 with h₁ | h₁
  · rw [h₁]
    norm_num [rareCutoffGreenProfile,rareHeatLogRatio]
  let x := -Real.log (p : ℝ)
  have hx : 0 < x := neg_pos.mpr (Real.log_neg h₀ h₁)
  have he : freeHeatSymbol 1 x = (p : ℝ) := by
    rw [freeHeatSymbol,neg_one_mul]
    exact (congrArg Real.exp (neg_neg _)).trans (Real.exp_log h₀)
  have hSym := cutoffGreenSymbol_eq_rareCutoffGreenProfile (t := 1) zero_lt_one hx
  rw [he,one_mul] at hSym
  rw [← hSym,Real.norm_of_nonneg (cutoffGreenSymbol_pos zero_lt_one hx).le]
  exact cutoffGreenSymbol_le_time hx

theorem rareFreeCorrectionContinuous_norm_le : ‖rareFreeCorrectionContinuous‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).2
  intro p
  change ‖rareFreeCorrectionProfile (p : ℝ)‖ ≤ 1
  have hp := p.2
  rcases eq_or_lt_of_le hp.1 with h₀ | h₀
  · rw [← h₀]
    norm_num [rareFreeCorrectionProfile]
  rcases eq_or_lt_of_le hp.2 with h₁ | h₁
  · rw [h₁]
    norm_num [rareFreeCorrectionProfile,rareHeatLogRatio]
  let x := -Real.log (p : ℝ)
  have hx : 0 < x := neg_pos.mpr (Real.log_neg h₀ h₁)
  have he : freeHeatSymbol 1 x = (p : ℝ) := by
    rw [freeHeatSymbol,neg_one_mul]
    exact (congrArg Real.exp (neg_neg _)).trans (Real.exp_log h₀)
  have hSym := correctionSymbol_eq_rareFreeCorrectionProfile (t := 1) zero_lt_one hx
  rw [he,inv_one,one_mul] at hSym
  rw [← hSym,Real.norm_of_nonneg (correctionSymbol_pos zero_lt_one hx).le]
  simpa only [inv_one] using correctionSymbol_le_inv_time zero_lt_one hx

theorem rareTorusCutoffGreen_eq_profile {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    rareTorusCutoffGreen L m t hm ht =
      (t : ℂ) • rareTorusHeatProfile (L := L) rareCutoffGreenContinuous m t hm.le ht.le := by
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  simp only [rareTorusCutoffGreen_repr,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,rareTorusHeatProfile_repr,← mul_assoc,← Complex.ofReal_mul]
  rw [cutoffGreenSymbol_eq_rareCutoffGreenProfile ht (rareMassiveTorusFrequency_pos hm k)]
  rfl

theorem rareTorusCorrection_eq_profile {m t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    rareTorusCorrection L m t hm ht =
      (t⁻¹ : ℝ) • rareTorusHeatProfile (L := L) rareFreeCorrectionContinuous m t hm.le ht.le := by
  ext f : 1
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  change (torusOperatorFourierBasis L).repr (rareTorusCorrection L m t hm ht f) k =
    (torusOperatorFourierBasis L).repr
      (((t⁻¹ : ℝ) : ℂ) • rareTorusHeatProfile rareFreeCorrectionContinuous m t hm.le ht.le f) k
  simp only [rareTorusCorrection,torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,rareTorusHeatProfile_repr,← mul_assoc,← Complex.ofReal_mul]
  rw [correctionSymbol_eq_rareFreeCorrectionProfile ht (rareMassiveTorusFrequency_pos hm k)]
  rfl

/-- The rescaled lower-cutoff correction and the cutoff Green operator each
have a fixed strong limit at a positive physical cutoff time. -/
theorem exists_rareEuclideanFreeOperators {t : ℝ} (ht : 0 < t) :
    ∃ G C : EuclideanRealL2 →L[ℝ] EuclideanRealL2,
      (∀ (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hm₀ : ∀ n, 0 < m n) (hs₀ : ∀ n, 0 < s n),
        Tendsto L atTop atTop → Tendsto m atTop (𝓝 0) → Tendsto s atTop (𝓝 t) →
        ∀ f : EuclideanRealL2,
          Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
            (@rareTorusCutoffGreen (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) f) atTop (𝓝 (G f)) ∧
          Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
            (@rareTorusCorrection (L n) (m n) (s n) (hL₀ n) (hm₀ n) (hs₀ n)) f) atTop (𝓝 (C f))) := by
  obtain ⟨G,_,hG⟩ := exists_rareEuclideanHeatProfile rareCutoffGreenContinuous ht
  obtain ⟨C,_,hC⟩ := exists_rareEuclideanHeatProfile rareFreeCorrectionContinuous ht
  refine ⟨t • G,t⁻¹ • C,fun L m s hL₀ hm₀ hs₀ hL hm hs f => ⟨?_,?_⟩⟩
  · have h := hG L m s hL₀ (fun n => (hm₀ n).le) hs₀ hL hm hs f
    refine (hs.smul h).congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change (s n) • rareCenteredRealize (rareTorusHeatProfile (L := L n) rareCutoffGreenContinuous
      (m n) (s n) (hm₀ n).le (hs₀ n).le) f =
      rareCenteredRealize (rareTorusCutoffGreen (L n) (m n) (s n) (hm₀ n) (hs₀ n)) f
    rw [rareTorusCutoffGreen_eq_profile,show ((s n : ℝ) : ℂ) • rareTorusHeatProfile (L := L n)
      rareCutoffGreenContinuous (m n) (s n) (hm₀ n).le (hs₀ n).le =
      (s n) • rareTorusHeatProfile (L := L n) rareCutoffGreenContinuous (m n) (s n) (hm₀ n).le (hs₀ n).le from rfl,
      map_smul,ContinuousLinearMap.smul_apply]
  · have h := hC L m s hL₀ (fun n => (hm₀ n).le) hs₀ hL hm hs f
    refine ((hs.inv₀ ht.ne').smul h).congr' (.of_forall fun n => ?_)
    letI : Fact (0 < L n) := hL₀ n
    change (s n)⁻¹ • rareCenteredRealize (rareTorusHeatProfile (L := L n) rareFreeCorrectionContinuous
      (m n) (s n) (hm₀ n).le (hs₀ n).le) f =
      rareCenteredRealize (rareTorusCorrection (L n) (m n) (s n) (hm₀ n) (hs₀ n)) f
    rw [rareTorusCorrection_eq_profile,map_smul,ContinuousLinearMap.smul_apply]

end FixedMass
