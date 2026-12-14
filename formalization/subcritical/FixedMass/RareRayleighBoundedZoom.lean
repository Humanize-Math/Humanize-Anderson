import FixedMass.RareRayleighSquare
import FixedMass.RareCorrectionOrder
import FixedMass.SharpSobolev

/-! The finite free gap and the deterministic local comparison in the
bounded-zoom Rayleigh argument of v9 §8.1. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem hasSum_freeCorrection_form {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => correctionSymbol τ (massiveFrequency m k) * ‖unitTorusFourier u k‖^2)
      ((⟪u,freeCorrection m τ hm hτ u⟫_ℂ).re) := by
  let e := (torusOperatorFourierBasis 1).repr
  have h : HasSum (fun k => ⟪e u k,e (freeCorrection m τ hm hτ u) k⟫_ℂ)
      ⟪e u,e (freeCorrection m τ hm hτ u)⟫_ℂ := lp.hasSum_inner (e u) (e _)
  have h' := Complex.reCLM.hasSum h
  rw [e.inner_map_map] at h'
  convert h' using 1
  funext k
  change _ = (⟪e u k,e (freeCorrection m τ hm hτ u) k⟫_ℂ).re
  rw [show e (freeCorrection m τ hm hτ u) k =
      (correctionSymbol τ (massiveFrequency m k) : ℂ) * e u k from freeCorrection_repr hm hτ u k]
  change correctionSymbol τ (massiveFrequency m k) * ‖e u k‖ ^ 2 =
    (⟪e u k,(correctionSymbol τ (massiveFrequency m k) : ℂ) • e u k⟫_ℂ).re
  rw [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact congrArg (correctionSymbol τ (massiveFrequency m k) * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

theorem graphRegularizedFree_gap {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusWeakGradientGraph) :
    τ⁻¹*‖p.1‖ ^ (2 : ℕ) ≤
      graphFreeEnergy m p+(⟪p.1,freeCorrection m τ hm hτ p.1⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hNorm : HasSum (fun k : Grid 4 => ‖unitTorusFourier p.1 k‖ ^ (2 : ℕ)) (‖p.1‖ ^ (2 : ℕ)) := by
    have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (e p.1)
    change HasSum (fun k => ‖e p.1 k‖ ^ (2 : ℝ≥0∞).toReal) (‖e p.1‖ ^ (2 : ℝ≥0∞).toReal) at h
    rw [ENNReal.toReal_ofNat,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
    simpa only [e.norm_map,Real.rpow_natCast] using h
  have hA := hNorm.mul_left τ⁻¹
  have hB := (hasSum_massiveFrequency_of_graph m hp).add (hasSum_freeCorrection_form hm hτ p.1)
  rw [← hA.tsum_eq,← hB.tsum_eq]
  refine Summable.tsum_le_tsum (fun k => ?_) hA.summable hB.summable
  simp only [Pi.mul_apply,Pi.add_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (inv_time_le_regularizedSymbol hτ (massiveFrequency_pos hm k)) (sq_nonneg _)

theorem graphScreenedEnergy_boundedZoom_lower {m τ κ err : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (U B : UnitTorusOperator)
    {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusWeakGradientGraph)
    (hB : 0 ≤ (⟪p.1,B p.1⟫_ℂ).re)
    (hU : (⟪p.1,U p.1⟫_ℂ).re ≤
      (1-κ)*(∑ j : Fin 4, ‖p.2 j‖ ^ (2 : ℕ))+(err/τ)*‖p.1‖ ^ (2 : ℕ)) :
    (κ-err)*‖p.1‖ ^ (2 : ℕ) ≤ τ*graphScreenedEnergy m τ hm hτ (U-B) p := by
  have hGap := graphRegularizedFree_gap hm hτ hp
  have hC := rareTorusCorrection_form_nonneg (L := 1) hm hτ p.1
  change 0 ≤ (⟪p.1,freeCorrection m τ hm hτ p.1⟫_ℂ).re at hC
  have hG : (∑ j : Fin 4, ‖p.2 j‖ ^ (2 : ℕ)) ≤
      graphFreeEnergy m p+(⟪p.1,freeCorrection m τ hm hτ p.1⟫_ℂ).re := by
    unfold graphFreeEnergy
    linarith only [hC,mul_nonneg hm.le (sq_nonneg ‖p.1‖)]
  have hLo := mul_le_mul_of_nonneg_left hGap hκ₀
  have hFrac := mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr hκ₁)
  have hFin : κ*(τ⁻¹*‖p.1‖ ^ (2 : ℕ)) - (err/τ)*‖p.1‖ ^ (2 : ℕ) ≤
      graphScreenedEnergy m τ hm hτ (U-B) p := by
    simp only [graphScreenedEnergy,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
    linarith only [hLo,hFrac,hB,hU]
  have h := mul_le_mul_of_nonneg_left hFin hτ.le
  convert h using 1
  field_simp [hτ.ne']
  ring

theorem graphScreenedEnergy_boundedZoom_profile_lower
    (hTalenti : TalentiSharpSobolev4) {strength ν m τ err : ℝ}
    (hstrength : 0 < strength) (hcrit : strength < lambdaCritical) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hm : 0 < m) (hτ : 0 < τ) (U B : UnitTorusOperator)
    {p : UnitTorusH1Ambient} (hp : p ∈ unitTorusWeakGradientGraph)
    (hB : 0 ≤ (⟪p.1,B p.1⟫_ℂ).re)
    {h u : Coordinates 4 → ℝ} {du : Fin 4 → Coordinates 4 → ℝ}
    (hh : MemLp h 2 volume) (hu : MemLp u 2 volume) (hdu : ∀ i, MemLp (du i) 2 volume)
    (hWeak : hasWeakGradient4 u du)
    (hCost : (∫ x, (h x) ^ 2) ≤ 2*ldBudget strength ν 0*varianceFlow strength 0)
    (hGradient : gradientEnergy4 du ≤ τ*(∑ j : Fin 4, ‖p.2 j‖ ^ (2 : ℕ)))
    (hPotential : τ*(⟪p.1,U p.1⟫_ℂ).re ≤ (∫ x, h x * (u x) ^ 2) + err*‖p.1‖ ^ (2 : ℕ)) :
    (1-Real.sqrt (1-ν)-err)*‖p.1‖ ^ (2 : ℕ) ≤ τ*graphScreenedEnergy m τ hm hτ (U-B) p := by
  let κ := 1-Real.sqrt (1-ν)
  have hκ₀ : 0 ≤ κ :=
    sub_nonneg.mpr ((Real.sqrt_le_sqrt (sub_le_self 1 hν)).trans_eq Real.sqrt_one)
  have hκ₁ : κ ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hAbs := (rareProfile_gradient_coercivity hTalenti hstrength hcrit
    (show (0 : ℝ) ≤ 1 from zero_le_one) hν₁ hh hu hdu hWeak hCost (added := 0) le_rfl).1
  change κ*gradientEnergy4 du+0 ≤ gradientEnergy4 du+0-∫ x, h x * (u x)^2 at hAbs
  have hP : τ*(⟪p.1,U p.1⟫_ℂ).re ≤
      τ*((1-κ)*(∑ j : Fin 4, ‖p.2 j‖ ^ (2 : ℕ))+(err/τ)*‖p.1‖ ^ (2 : ℕ)) := by
    have h' := show τ*(⟪p.1,U p.1⟫_ℂ).re ≤
        (1-κ)*gradientEnergy4 du+err*‖p.1‖ ^ (2 : ℕ) by linarith only [hAbs,hPotential]
    refine h'.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left hGradient (sub_nonneg.mpr hκ₁)) _).trans_eq ?_)
    field_simp [hτ.ne'] <;> ring
  exact graphScreenedEnergy_boundedZoom_lower hm hτ hκ₀ hκ₁ U B hp hB
    (le_of_mul_le_mul_left hP hτ)

end FixedMass
