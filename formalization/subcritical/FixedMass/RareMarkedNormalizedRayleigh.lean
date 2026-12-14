import FixedMass.PhysicalActivationRareIntake
import FixedMass.RareRayleighBoundedZoomDirichlet
import FixedMass.RareRayleighMarkedApproximation
import FixedMass.RareRayleighDilationTail
import FixedMass.RareCenteredTestedLaplacian

/-! A true pre-modification activation witness supplies a real normalized
Dirichlet graph test and its centered Euclidean realization. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareMarkedNormalizedRayleighUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unitTorusH10_rayleighPart_mem (A : ℂ →L[ℝ] ℂ) {G : Set UnitTorus}
    {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusH10 G) :
    (rareRayleighL2Part A p.1,fun j => rareRayleighL2Part A (p.2 j)) ∈ unitTorusH10 G := by
  let F (z : UnitTorusH1Ambient) : UnitTorusH1Ambient :=
    (rareRayleighL2Part A z.1,fun j => rareRayleighL2Part A (z.2 j))
  have hC : Continuous F :=
    ((rareRayleighL2Part A).continuous.comp continuous_fst).prodMk
      (continuous_pi fun j => (rareRayleighL2Part A).continuous.comp ((continuous_apply j).comp continuous_snd))
  have hClosed : IsClosed (F ⁻¹' unitTorusH10 G) := isClosed_closure.preimage hC
  suffices p ∈ F ⁻¹' unitTorusH10 G from this
  apply closure_minimal _ hClosed hp
  rintro z ⟨f,hf,hSupport,rfl⟩
  apply subset_closure
  exact ⟨rareRayleighSmoothPart A f,rareRayleighSmoothPart_contDiff A hf,
    (rareRayleighSmoothPart_support A f).trans hSupport,(rareRayleighSmoothPart_graph A hf).symm⟩

set_option maxHeartbeats 2300000 in
theorem exists_real_normalized_rayleigh_of_strict_energy {m τ E : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator)
    (hU : ∀ f, unitTorusL2Conjugation (U f) = U (unitTorusL2Conjugation f))
    {G : Set UnitTorus} (p : UnitTorusH1Ambient) (hp : p ∈ unitTorusH10 G)
    (hEnergy : τ*graphScreenedEnergy m τ hm hτ U p < E*‖p.1‖^2) :
    ∃ z : unitTorusRayleighTest G,
      unitTorusL2Conjugation z.1.1 = z.1.1 ∧ τ*graphScreenedEnergy m τ hm hτ U z.1 < E := by
  let pr : UnitTorusH1Ambient :=
    (rareRayleighL2Part rareRayleighRe p.1,fun j => rareRayleighL2Part rareRayleighRe (p.2 j))
  let pi : UnitTorusH1Ambient :=
    (rareRayleighL2Part rareRayleighIm p.1,fun j => rareRayleighL2Part rareRayleighIm (p.2 j))
  have hSplit : graphScreenedEnergy m τ hm hτ U p =
      graphScreenedEnergy m τ hm hτ U pr + graphScreenedEnergy m τ hm hτ U pi :=
    rareGraphScreenedEnergy_split hm hτ U hU p
  have hNorm : ‖p.1‖^(2:ℕ) = ‖pr.1‖^(2:ℕ)+‖pi.1‖^(2:ℕ) := rareRayleigh_norm_sq_split p.1
  rw [hSplit,hNorm,mul_add,mul_add] at hEnergy
  have hReOrIm : ∃ z : UnitTorusH1Ambient, z ∈ unitTorusH10 G ∧
      unitTorusL2Conjugation z.1 = z.1 ∧ τ*graphScreenedEnergy m τ hm hτ U z < E*‖z.1‖^2 := by
    by_cases h : τ*graphScreenedEnergy m τ hm hτ U pr < E*‖pr.1‖^2
    · exact ⟨pr,unitTorusH10_rayleighPart_mem rareRayleighRe hp,(rareRayleighL2Part_conj p.1).1,h⟩
    · exact ⟨pi,unitTorusH10_rayleighPart_mem rareRayleighIm hp,(rareRayleighL2Part_conj p.1).2,
        by linarith only [hEnergy,le_of_not_gt h]⟩
  obtain ⟨z,hZ,hzReal,hzE⟩ := hReOrIm
  have hz0 : z.1 ≠ 0 := by
    intro hz
    rw [graphScreenedEnergy,graphFreeEnergy,hz,map_zero,inner_zero_left,Complex.zero_re,add_zero,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,zero_add] at hzE
    exact (not_lt_of_ge (mul_nonneg hτ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))) hzE
  have hzPos : 0 < ‖z.1‖ := norm_pos_iff.mpr hz0
  let c : ℂ := (‖z.1‖⁻¹ : ℝ)
  have hc : ‖c‖ = ‖z.1‖⁻¹ := (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr hzPos.le))
  have hCN : ‖(c • z).1‖ = 1 := by
    rw [show (c • z).1 = c • z.1 from rfl,norm_smul,hc,inv_mul_cancel₀ hzPos.ne']
  refine ⟨⟨c • z,unitTorusH10_smul_mem c hZ,hCN⟩,?_,?_⟩
  · change unitTorusL2Conjugation (c • z.1) = c • z.1
    rw [unitTorusL2Conjugation_smul,hzReal,show conj c = c from Complex.conj_ofReal _]
  · change τ*graphScreenedEnergy m τ hm hτ U (c • z) < E
    rw [graphScreenedEnergy_smul hm hτ U c z,hc,← mul_left_comm]
    exact (mul_lt_mul_of_pos_left hzE (sq_pos_of_pos (inv_pos.mpr hzPos))).trans_eq
      (by field_simp [hzPos.ne'] <;> ring)

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 3500 in
theorem exists_centered_real_activation_rayleigh {Ω : Type*} [MeasurableSpace Ω]
    (L : ℝ) [Fact (0 < L)] {m : ℝ} (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection Ω) (p : Ω)
    (hWidth : 0 < q.width) (hδ : 0 < q.delta)
    (hRare : screeningEnergy m hm q U p 0 < 5*q.delta) :
    let M := L*(q.width/2)
    let τ := q.radius^2
    let hτ := pow_pos q.radius_pos 2
    ∃ (z : unitTorusRayleighTest (closedBall (0 : UnitTorus) (q.width/2))) (u : EuclideanRealL2),
      unitTorusL2Conjugation z.1.1 = z.1.1 ∧
      τ*graphScreenedEnergy m τ hm hτ (U.operator p) z.1 < 6*q.delta ∧
      ‖u‖ = 1 ∧ rareTorusRescaling L z.1.1 = rareCenteredComplexRestriction L u ∧
      centeredTorusL2Embedding L (rareCenteredTorusRestriction L u) = u ∧
      (∫ x in (closedBall (0 : Coordinates 4) M)ᶜ, (u x)^2) = 0 := by
  intro M τ hτ
  letI := nonempty_unitTorusRayleighTest_closedBall (0:UnitTorus) (half_pos hWidth)
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt
    (f := fun z : unitTorusRayleighTest (closedBall (0:UnitTorus) (q.width/2)) =>
      τ*graphScreenedEnergy m τ hm hτ (U.operator p) z.1) hRare
  have hStrict : τ*graphScreenedEnergy m τ hm hτ (U.operator p) v.1 < (6*q.delta)*‖v.1.1‖^2 := by
    rw [v.2.2,one_pow,mul_one]
    exact hv.trans (by linarith only [hδ])
  obtain ⟨z,hz,hE⟩ := exists_real_normalized_rayleigh_of_strict_energy hm hτ (U.operator p)
    (U.operator_conjugation_commutes p) v.1 v.2.1 hStrict
  let u := rareCenteredUnitRealification L z.1.1
  have hU : ‖u‖ = 1 := (rareCenteredUnitRealification_norm_eq L z.1.1 hz).trans z.2.2
  have hChart : rareTorusRescaling L z.1.1 = rareCenteredComplexRestriction L u :=
    (RareRayleighScales.centeredRestriction_realification_of_real L z.1.1 hz).symm
  have hEmbed : centeredTorusL2Embedding L (rareCenteredTorusRestriction L u) = u :=
    (rareCenteredUnitRealification_eq_embedding_of_rescaling_restriction L z.1.1 u hChart).symm
  have hR : L⁻¹*M = q.width/2 := by
    dsimp only [M]
    rw [← mul_assoc,inv_mul_cancel₀ (Fact.out : 0 < L).ne',one_mul]
  let F := (closedBall (0:UnitTorus) (q.width/2))ᶜ
  have hF : MeasurableSet F := isClosed_closedBall.measurableSet.compl
  have hOff := unitTorusH10_ae_eq_zero_off isClosed_closedBall.measurableSet z.2.1
  have hZero : restrictedTorusL2 F hF z.1.1 = 0 := by
    apply Lp.ext
    have hCoe : ⇑(restrictedTorusL2 F hF z.1.1) =ᵐ[(volume : Measure UnitTorus)] F.indicator z.1.1 :=
      MemLp.coeFn_toLp _
    filter_upwards [hCoe,hOff,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx hOffx h0
    rw [hx,h0]
    by_cases h : x ∈ F
    · rw [indicator_of_mem h,hOffx h]; rfl
    · rw [indicator_of_not_mem h]; rfl
  have hTail : (∫ x in (closedBall (0 : Coordinates 4) M)ᶜ, (u x)^2) ≤ 0 := by
    have h := rareCentered_rescaling_tail_le L 1 z.1.1 M
    dsimp only at h
    rw [hR,hZero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    rw [Complex.ofReal_one,one_smul] at h
    exact h
  exact ⟨z,u,hz,hE,hU,hChart,hEmbed,le_antisymm hTail (integral_nonneg fun _ => sq_nonneg _)⟩

end FixedMass
