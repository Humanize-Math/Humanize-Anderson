import FixedMass.PhysicalPointMeanScale
import FixedMass.PhysicalArityMeanBand
import FixedMass.PhysicalArityProfileDiagonal
import FixedMass.CumulantNormAlgebra
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The projected first cumulant and the true normalized mean band
control the resmoothed physical mean at the observation radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem integral_physicalMeanKernel_translate_of_stationary
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {t : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator)
    (hStat : ∀ a x, physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ V) ((a+·) ∘ x) =
      physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ V) x) (x y : UnitTorus) :
    (∫ p, physicalHeatSmoothedKernel ht (V p) (x,y) ∂μ) =
      ∫ p, physicalHeatSmoothedKernel ht (V p) (0,y-x) ∂μ := by
  let arg (i : Fin 1 × Bool) : UnitTorus := if i.2 then y-x else 0
  have h := hStat x arg
  unfold physicalHeatCumulant at h
  simpa only [uvOrderedCumulant_fin_one,arg,comp_apply,Bool.false_eq_true,if_false,if_true,
    add_zero,add_sub_cancel] using h

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3000 in
theorem exists_physicalEarlyPointMean_of_ordinary_band
    {m δ α a : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (ha : 1 < a) :
    ∃ B γ K : ℝ, 0 ≤ B ∧ 0 < γ ∧ 0 ≤ K ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp R v A D H : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hBc : 0 ≤ Bclamp)
      (hR : 0 < R) [Fact (0 < (1:ℝ)/R)] (hA : 0 ≤ A) (hD : 0 ≤ D) (hH : 0 ≤ H)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius),
    let b := Real.exp v*r₀
    let hb := mul_pos (Real.exp_pos v) hr₀
    let αb := mul_pos hα (sq_pos_of_pos hb)
    let αR := mul_pos hα (sq_pos_of_pos hR)
    let μ := physicalScreeningProductLaw P L q
    let init := clampedScreeningInitial hBc strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init q
    let Uraw := physicalScreeningOnProduct m hm init q
    let Kb := cutoffGreen m (b^2) hm (pow_pos hb 2)
    let V := effectivePotential Kb ∘ U.operator
    let Vraw := effectivePotential Kb ∘ Uraw.operator
    let F := physicalRelativeCumulant μ αb (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder
    R = a*b → b ≤ 1 → 2*Real.pi*b ≤ 1 → 4*(α*b^2) ≤ 1 → 2*Real.sqrt (2*α) ≤ 1/R →
    (∀ p, physicalScreeningGapAt m hm hb δ (U.operator p)) →
    |physicalNormalizedMean P L m hm r₀ hBc strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      q (unitTorusConstantDomain : UnitTorusL2) (counterterm,v)| ≤ A →
    ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*b^2) F) ≤ D →
    ∀ x y : UnitTorus,
      (1+dist x y/R)^16*|∫ p, R^6*(physicalHeatSmoothedKernel αR (Vraw p) (x,y)).re ∂μ| ≤
        B*((1+H)^8*(K*A+D)+Real.exp (-(γ/2)*H)) := by
  obtain ⟨B,γ,hB,hγ,hPoint⟩ := exists_physicalEarlyPointMean_le hm hδ hα ha
  obtain ⟨C,hC,hNorm⟩ := scaledCumulantNorm_le_diagonal_add_remainder (L := 1) (n := 1) hα
  refine ⟨B,γ,C,hB,hγ,hC,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp R v A D H hr₀ hε hBc hR _ hA hD hH strength counterterm L n q
    b hb αb αR μ init U Uraw Kb V Vraw F hRatio hb₁ hπ hTime hPer hGap hMean hProj x y
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let M := U.bound+U.bound^2*(δ/b^2)⁻¹
  have hM : 0 ≤ M := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
  have hV (f : UnitTorusL2) : Measurable (fun p ↦ V p f) :=
    (U.measurable_effectiveAction m (b^2) hm (pow_pos hb 2) f).fst
  have hBound (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    have h := (effective_fields_norm_le hm (pow_pos hb 2) (div_pos hδ (sq_pos_of_pos hb)) (U.operator ω)
      (U.operator_inner_symmetric ω) (hGap ω)).1
    exact h.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (by positivity)))
  have hEq : V = Vraw ∘ validScreeningSample := by
    funext p
    change effectivePotential Kb ((physicalScreeningValidOnProduct hm init q).operator p) = _
    rw [physicalScreeningValidOnProduct_operator]
    rfl
  have hStat {t : ℝ} (ht : 0 < t) (u : UnitTorus) (z : Fin 1 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ V) ((u+·) ∘ z) =
        physicalHeatCumulant μ ht (fun _ : Fin 1 ↦ V) z := by
    rw [hEq,physicalHeatCumulant_comp_validScreeningSample P L q ht (fun _ : Fin 1 ↦ Vraw)]
    exact physicalEffectiveCumulant_translate ht φ W m (b^2) hm (pow_pos hb 2) hBc hε
      strength counterterm L q (fun _ : Fin 1 ↦ false) z u
  let G := physicalHeatCumulant μ αb (fun _ : Fin 1 ↦ V)
  have hG : Continuous G := continuous_physicalHeatCumulant_of_operator_bound μ αb hM _
    (fun _ ↦ hV) (fun _ ↦ hBound)
  have hF : Continuous F := wilsonEndpointRelativeProfile_continuous physicalMeanEndpointOrder.symm hG
  have hFInt : Integrable F := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMass : (∫ z,F z) = physicalArityFullMass μ αb V 1 := by
    have h := wilsonEndpointRelativeMass_eq_global physicalMeanEndpointOrder.symm G hG (hStat αb)
    simpa only [one_pow,one_smul,F,G,physicalArityFullMass] using h
  have hVEq : ordinaryEffectivePath hm r₀ U.operator v = V :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hb U.operator v rfl
  have hTrueMass : b^2*‖physicalArityFullMass μ αb V 1‖ ≤ A := by
    have h := physicalArityFullMass_one_scaled_norm_eq_physicalNormalizedMean φ W hm hr₀ αb hδ hBc
      strength counterterm L v q hGap
    rw [hVEq,← unitTorusConstantDomain_coe_eq_fourierBasis] at h
    exact h.le.trans hMean
  have hProfile : ordinaryCumulantNorm 1 b F ≤ C*A+D := by
    have h := hNorm hb 2 F hFInt
    rw [hMass,zpow_ofNat] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hTrueMass hC) hProj)
  have h0 := hPoint μ hb hR hRatio (by positivity : 0 ≤ C*A+D) hH hb₁ hπ hTime hPer U hGap
    (hStat αb) hProfile (y-x)
  have hTrans := integral_physicalMeanKernel_translate_of_stationary μ αR V (hStat αR) x y
  have hAE : V =ᵐ[μ] Vraw := (ae_validScreeningSample_eq P L q).mono fun p hp ↦ by
    simpa only [hEq,comp_apply,id_eq] using congrArg Vraw hp
  have hI : Integrable (fun p ↦ physicalHeatSmoothedKernel αR (V p) (x,y)) μ := by
    let B₀ := ‖physicalHeatVector αR x‖*M*‖physicalHeatVector αR y‖
    refine (integrable_const B₀).mono' ((innerSL ℂ (physicalHeatVector αR x)).measurable.comp
      (hV (physicalHeatVector αR y))).aestronglyMeasurable ?_
    exact ae_of_all _ fun p ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((V p).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hBound p) (norm_nonneg _))) (norm_nonneg _) |>.trans_eq (mul_assoc _ _ _).symm)
  have hKAE := hAE.mono fun p hp ↦ congrArg (fun T ↦ physicalHeatSmoothedKernel αR T (x,y)) hp
  have hIRaw := hI.congr hKAE
  have hRe := integral_re (𝕜 := ℂ) hIRaw
  change (∫ p, (physicalHeatSmoothedKernel αR (Vraw p) (x,y)).re ∂μ) =
    (∫ p, physicalHeatSmoothedKernel αR (Vraw p) (x,y) ∂μ).re at hRe
  have hSame : (∫ p, physicalHeatSmoothedKernel αR (V p) (x,y) ∂μ) =
      ∫ p, physicalHeatSmoothedKernel αR (Vraw p) (x,y) ∂μ := integral_congr_ae hKAE
  have hDist : dist x y = dist (y-x) 0 := by rw [dist_comm x y,← dist_sub_right y x x,sub_self]
  rw [integral_const_mul,abs_mul,abs_of_nonneg (pow_nonneg hR.le 6),hRe,
    ← hSame,hTrans]
  let w := (1+dist x y/R)^16
  have hw : 0 ≤ w := pow_nonneg (add_nonneg zero_le_one (div_nonneg dist_nonneg hR.le)) _
  let I := ∫ p, physicalHeatSmoothedKernel αR (V p) (0,y-x) ∂μ
  change w*(R^6*|I.re|) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm I)
    (pow_nonneg hR.le _)) hw).trans ?_
  change w*(R^6*‖I‖) ≤ _
  rw [← mul_assoc,mul_comm w (R^6)]
  simpa only [uvScaledRelativeWeight,w,hDist,I] using h0

end FixedMass
