import FixedMass.RareMarkedFreeRemainder
import FixedMass.RareMarkedMeanLimit

/-! The tested free-source correction tends to zero for the actual marked
response once the selected smoothed-potential profiles have been extracted. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
namespace RareRayleighScales
noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
local instance rareMarkedFreeRemainderLimitUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem centeredMarkedSmoothing_eq_transport (d : RareRayleighScales) {α : ℝ}
    (hα : 0 < α) (j n : ℕ) :
    d.centeredMarkedSmoothing hα j n = @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareTransportOperator (d.L n) (d.hL₀ n) (terminalSmoothing α (d.τ j n) hα.le (d.hτ₀ j n))) :=
  (@rareCenteredRealize_transport_terminalSmoothing (d.L n) (d.hL₀ n) α (d.τ j n) hα.le (d.hτ₀ j n)).symm

private theorem centeredMarkedSmoothing_norm_le (d : RareRayleighScales) {α : ℝ}
    (hα : 0 < α) (j n : ℕ) : ‖d.centeredMarkedSmoothing hα j n‖ ≤ 1 := by
  letI : Fact (0 < d.L n) := d.hL₀ n
  rw [d.centeredMarkedSmoothing_eq_transport hα j n]
  refine (rareCenteredRealize_norm_le _).trans ?_
  rw [rareTransportOperator_norm,terminalSmoothing_eq_torusFourierHeat]
  exact torusFourierHeat_norm_le _ _

private theorem exists_centeredCutoffGreen_strong_limit_with_norm (d : RareRayleighScales)
    {m : ℝ} (hm : 0 < m) (j : ℕ) :
    ∃ G : EuclideanRealL2 →L[ℝ] EuclideanRealL2, ‖G‖ ≤ (d.η j)^2 ∧
      ∀ φ : EuclideanRealL2,
        Tendsto (fun n => @rareCenteredRealize (d.L n) (d.hL₀ n)
          (@rareTorusCutoffGreen (d.L n) (d.mass m n) (d.s j n) (d.hL₀ n)
            (d.mass_pos hm n) (d.s_pos j n)) φ) atTop (𝓝 (G φ)) := by
  let t := (d.η j)^2
  have ht : 0 < t := sq_pos_of_pos (d.hη₀ j)
  obtain ⟨G,hGN,hG⟩ := exists_rareEuclideanHeatProfile rareCutoffGreenContinuous ht
  refine ⟨t • G,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ ht.le
    intro f
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left ((G.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (hGN.trans rareCutoffGreenContinuous_norm_le) (norm_nonneg _)).trans_eq (one_mul _))) ht.le
  intro φ
  have h := hG d.L (d.mass m) (d.s j) d.hL₀ (fun n => (d.mass_pos hm n).le)
    (d.s_pos j) d.hL (d.mass_lim m) (d.hs j) φ
  refine ((d.hs j).smul h).congr' (.of_forall fun n => ?_)
  letI : Fact (0 < d.L n) := d.hL₀ n
  change d.s j n • rareCenteredRealize (rareTorusHeatProfile (L := d.L n) rareCutoffGreenContinuous
    (d.mass m n) (d.s j n) (d.mass_pos hm n).le (d.s_pos j n).le) φ =
      rareCenteredRealize (rareTorusCutoffGreen (d.L n) (d.mass m n) (d.s j n)
        (d.mass_pos hm n) (d.s_pos j n)) φ
  rw [rareTorusCutoffGreen_eq_profile (d.mass_pos hm n) (d.s_pos j n)]
  change _ = rareCenteredRealize (d.s j n • rareTorusHeatProfile (L := d.L n) rareCutoffGreenContinuous
    (d.mass m n) (d.s j n) (d.mass_pos hm n).le (d.s_pos j n).le) φ
  rw [map_smul,ContinuousLinearMap.smul_apply]

private theorem rareTorusCutoffGreen_eq_transport (L : ℝ) [Fact (0 < L)] {m τ : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) :
    rareTorusCutoffGreen L (m/L^2) (L^2*τ) (div_pos hm (sq_pos_of_pos (Fact.out : 0 < L)))
      (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ) =
      ((L^2:ℝ):ℂ) • rareTransportOperator L (cutoffGreen m τ hm hτ) := by
  ext v : 1
  obtain ⟨f,rfl⟩ := (rareTorusRescaling L).surjective v
  rw [ContinuousLinearMap.smul_apply,rareTransportOperator_apply]
  exact rareTorusCutoffGreen_rescale L hm hτ f

/-- Weak convergence to zero of the adjoint correction applied to the
fixed tested source. The smoothed-potential convergence refers to the same
physical samples and the actual rescaled kernel operator. -/
theorem tendsto_centeredMarked_free_remainder_weak (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (sample : ℕ → ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (sample j n)))
    {Q q B : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hScale : ∀ j, d.η j ≤ Q*q^j)
    (k : EuclideanRealL2) (w : ℕ → EuclideanRealL2)
    (hProfile : ∀ j, Tendsto (fun n => @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n)
        ((U j n).operator (sample j n))) k) atTop (𝓝 (w j)))
    (hPoly : ∀ j, ‖w j‖ ≤ B*((j:ℝ)+1)^4) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (sample j n))
    let S := d.centeredMarkedSmoothing hα
    let z (j n : ℕ) := W (j,n) k-S j n k
    ∃ C ≥ 0, (∀ᶠ p in rareIteratedLimit, ‖z p.1 p.2‖ ≤ C) ∧
      ∀ φ, Tendsto (fun p : ℕ × ℕ => ⟪φ,z p.1 p.2⟫_ℝ) rareIteratedLimit (𝓝 0) := by
  intro W S z
  let C₀ := (m+1+α⁻¹)/δ
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hGap' (j n : ℕ) (v : UnitTorusDomain) : (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) ((U j n).operator (sample j n)) v⟫_ℂ).re := by
    simpa only [physicalScreeningGapAt,Real.sq_sqrt (d.hτ₀ j n).le] using hGap j n v
  let C := (C₀+1)*‖k‖
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hC₀ zero_le_one) (norm_nonneg _)
  have hBound : ∀ᶠ p in rareIteratedLimit, ‖z p.1 p.2‖ ≤ C := by
    filter_upwards [d.centeredMarkedResponse_eventually_norm_le hm hδ hα U sample hGap'] with p hp
    have hW : ‖W p‖ ≤ C₀ := hp
    have hS := d.centeredMarkedSmoothing_norm_le hα p.1 p.2
    refine (norm_sub_le _ _).trans ((add_le_add
      (((W p).le_opNorm k).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _)))
      (((S p.1 p.2).le_opNorm k).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)))).trans_eq ?_)
    dsimp only [C]
    ring
  refine ⟨C,hC,hBound,?_⟩
  let G (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
    (@rareTorusCutoffGreen (d.L n) (d.mass m n) (d.s j n) (d.hL₀ n) (d.mass_pos hm n) (d.s_pos j n))
  choose G₀ hG₀ hG using d.exists_centeredCutoffGreen_strong_limit_with_norm hm
  let H (j : ℕ) := rareEuclideanHeatAtTime (α*(d.η j)^2)
  have hS (j : ℕ) (φ : EuclideanRealL2) : Tendsto (fun n => S j n φ) atTop (𝓝 (H j φ)) := by
    have hTime : 0 < α*(d.η j)^2 := mul_pos hα (sq_pos_of_pos (d.hη₀ j))
    change Tendsto _ atTop (𝓝 (rareEuclideanHeatAtTime (α*(d.η j)^2) φ))
    rw [rareEuclideanHeatAtTime,dif_pos hTime]
    exact tendsto_rareCenteredHeat_strong d.L (fun n => α*d.s j n) d.hL₀
      (fun n => mul_pos hα (d.s_pos j n)) hTime d.hL ((d.hs j).const_mul α) φ
  have hH (φ : EuclideanRealL2) : Tendsto (fun j => H j φ) atTop (𝓝 φ) := by
    have hTime : Tendsto (fun j => α*(d.η j)^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using (d.hη.pow 2).const_mul α
    exact (tendsto_rareEuclideanHeatAtTime_zero φ).comp hTime
  let A (j n : ℕ) := @rareCenteredRealize (d.L n) (d.hL₀ n)
    (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n)
      ((U j n).operator (sample j n)))
  let wL (j n : ℕ) := A j n k
  let D (j : ℕ) := ‖w j‖+1
  have hD (j : ℕ) : 0 ≤ D j := add_nonneg (norm_nonneg _) zero_le_one
  have hWBound (j : ℕ) : ∀ᶠ n in atTop, ‖wL j n‖ ≤ D j :=
    (hProfile j).norm.eventually_le_const (lt_add_one _)
  have hW (j : ℕ) (φ : EuclideanRealL2) :
      Tendsto (fun n => ⟪φ,wL j n⟫_ℝ) atTop (𝓝 ⟪φ,w j⟫_ℝ) :=
    tendsto_const_nhds.inner (hProfile j)
  have hOuter : Tendsto (fun j => ‖G₀ j‖*‖w j‖) atTop (𝓝 0) := by
    have hP : Tendsto (fun j : ℕ => B*(((j:ℝ)+1)^4*(d.η j)^2)) atTop (𝓝 0) := by
      simpa only [Real.rpow_two,mul_zero] using
        (tendsto_rare_geometric_polynomial d.η d.hη₀ hQ hq hq₁ hScale (by norm_num : (0:ℝ) < 2) 4).const_mul B
    refine squeeze_zero' (.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ hP
    exact .of_forall fun j => (mul_le_mul (hG₀ j) (hPoly j) (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hEq (φ : EuclideanRealL2) (j : ℕ) : ∀ᶠ n in atTop,
      ⟪S j n φ,z j n⟫_ℝ = ⟪G j n φ,wL j n⟫_ℝ := by
    apply Filter.Eventually.of_forall
    intro n
    letI : Fact (0 < d.L n) := d.hL₀ n
    have hG' : G j n = rareCenteredRealize
        (((d.L n)^2:ℝ) • rareTransportOperator (d.L n) (cutoffGreen m (d.τ j n) hm (d.hτ₀ j n))) :=
      congrArg (@rareCenteredRealize (d.L n) (d.hL₀ n))
        (rareTorusCutoffGreen_eq_transport (d.L n) hm (d.hτ₀ j n))
    change ⟪d.centeredMarkedSmoothing hα j n φ,W (j,n) k-d.centeredMarkedSmoothing hα j n k⟫_ℝ = _
    rw [d.centeredMarkedSmoothing_eq_transport hα j n,hG']
    exact rareCenteredMarked_free_test_identity (d.L n) hm hα (d.hτ₀ j n) ((U j n).operator (sample j n)) k φ
  exact tendsto_rareMarkedCorrection_of_tests S G H G₀ z wL w hS hG hH hW D hD hWBound hOuter hC hBound hEq

/-- The tested adjoint correction against the actual strongly convergent
free-source expression on the selected rare resolvent sequence. -/
theorem tendsto_centeredMarked_free_remainder_of_profile (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (U : ℕ → ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (hGap : ∀ j n, physicalScreeningGapAt m hm (Real.sqrt_pos.mpr (d.hτ₀ j n)) δ ((U j n).operator (ω n)))
    (b : ℕ) (R : EuclideanRealL2 →L[ℝ] EuclideanRealL2) (f k : RareWeakPDETest)
    (hR : ∀ x y, Tendsto (fun n => ⟪x,d.centeredInverse hm (fun j n => (U j n).operator (ω n)) b n y⟫_ℝ)
      atTop (𝓝 ⟪x,R y⟫_ℝ))
    {Q q B : ℝ} (hQ : 0 ≤ Q) (hq : 0 < q) (hq₁ : q < 1)
    (hScale : ∀ j, d.η j ≤ Q*q^j)
    (w : ℕ → EuclideanRealL2)
    (hProfile : ∀ j, Tendsto (fun n => @rareCenteredRealize (d.L n) (d.hL₀ n)
      (@rareScaledSmoothedPotential (d.L n) m α (d.τ j n) (d.hL₀ n) hm hα.le (d.hτ₀ j n)
        ((U j n).operator (ω n))) k.asLp) atTop (𝓝 (w j)))
    (hPoly : ∀ j, ‖w j‖ ≤ B*((j:ℝ)+1)^4) :
    let W := d.centeredMarkedResponse hm hα (fun j n => (U j n).operator (ω n))
    let S := d.centeredMarkedSmoothing hα
    let u (n : ℕ) := d.centeredInverse hm (fun j n => (U j n).operator (ω n)) b n f.asLp
    let fL (n : ℕ) := @centeredTorusL2Embedding (d.L n) (d.hL₀ n)
      (@rareCenteredTorusRestriction (d.L n) (d.hL₀ n) f.asLp)
    Tendsto (fun p : ℕ × ℕ => ⟪W p k.asLp-S p.1 p.2 k.asLp,fL p.2-d.centeredCorrection hm b p.2 (u p.2)⟫_ℝ)
      rareIteratedLimit (𝓝 0) := by
  intro W S u fL
  obtain ⟨C,hC,hBound,hWeak⟩ := d.tendsto_centeredMarked_free_remainder_weak
    hm hδ hα U (fun _ => ω) hGap hQ hq hq₁ hScale k.asLp w hProfile hPoly
  have hF : Tendsto fL atTop (𝓝 f.asLp) :=
    tendsto_centeredTorusL2Embedding_restriction d.L d.hL₀ d.hL f.asLp
  have hCorr : Tendsto (fun n => d.centeredCorrection hm b n (u n)) atTop
      (𝓝 (d.correction b (R f.asLp))) :=
    (d.centeredInverse_tested_linear_limits hm hδ U ω b (hGap b) R f k hR).1
  exact tendsto_rareMarkedCorrection_pairing (fun j n => W (j,n) k.asLp-S j n k.asLp)
    hC hBound hWeak (fun n => fL n-d.centeredCorrection hm b n (u n))
      (f.asLp-d.correction b (R f.asLp)) (hF.sub hCorr)

end
end RareRayleighScales
end FixedMass
