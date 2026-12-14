import FixedMass.PhysicalMarkedMeanSpatial
import FixedMass.PhysicalCumulantValidMarks

/-! The actual zero-mode derivative, using the all-sample gap on the
valid representative of the Gaussian--Poisson experiment. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
theorem physicalMarkedMeanValid_hasDerivAt_anchoredMixedCovariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr : 0 < r₀) {α : ℝ} (hα : 0 < α) (hα' : α < 1 / 2)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (strength C : ℝ)
    {n : ℕ} (q : Fin n → ScreeningRadius) {s δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningOnProduct m hm U₀ q
    let Uv := physicalScreeningValidOnProduct hm U₀ q
    (∀ t ∈ Metric.ball s δ, ∀ p (u : UnitTorusDomain), c*‖(u : UnitTorusL2)‖^2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m (cutoffTime r₀ t) hm (cutoffTime_pos hr t) (Uv.operator p) u⟫_ℂ).re) →
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let V := ordinaryEffectivePath hm r₀ U.operator s
    let J (t : ℝ) p := effectiveMarked (cutoffGreenLog m hm r₀ t) (U.operator p)
    let e := torusOperatorFourierBasis 1 0
    let a := ∫ p,kernelPair (V p) e e ∂μ
    let j (t : ℝ) := ∫ p,kernelPair (J t p) e e ∂μ
    let K := physicalResidualConnector m α τ
    let F (A B : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
      physicalRelativeCumulant μ ht (![A,B] : Fin 2 → _) coarseCovarianceOrder
    HasDerivAt j (2*(heatConnectorWeight m τ 0 : ℂ)*(a*j s)+
      (∫ z,K (z 0-z 1)*F V (J s) z)+(∫ z,K (z 0-z 1)*F (J s) V z)) s := by
  intro μ U₀ U Uv hGap τ ht V J e a j K F
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let Vv := ordinaryEffectivePath hm r₀ Uv.operator s
  let Jv (t : ℝ) p := effectiveMarked (cutoffGreenLog m hm r₀ t) (Uv.operator p)
  let E (mark : Bool) := if mark then J s else V
  let Ev (mark : Bool) := if mark then Jv s else Vv
  let jv (t : ℝ) := ∫ p,kernelPair (Jv t p) e e ∂μ
  let H := cutoffHeatLog m hr s
  have hJae (t : ℝ) : Jv t =ᵐ[μ] J t := (ae_validScreeningSample_eq P L q).mono fun p hp => by
    change effectiveMarked _ (Uv.operator p) = effectiveMarked _ (U.operator p)
    rw [physicalScreeningValidOnProduct_operator,hp,id_eq]
  have hVae : Vv =ᵐ[μ] V := (ae_validScreeningSample_eq P L q).mono fun p hp => by
    change effectivePotential _ (Uv.operator p) = effectivePotential _ (U.operator p)
    rw [physicalScreeningValidOnProduct_operator,hp,id_eq]
  have hE (mark : Bool) : Ev mark =ᵐ[μ] E mark := by
    cases mark
    · exact hVae
    · exact hJae s
  have hjv : jv = j := funext fun t => integral_congr_ae ((hJae t).mono fun _ h => congrArg (fun A => kernelPair A e e) h)
  have hUnit (t : ℝ) (ht : t ∈ Metric.ball s δ) (p) : IsUnit (1-Uv.operator p*cutoffGreenLog m hm r₀ t) := by
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr t)]
    exact screenedFactor_isUnit_of_positive_gap hm (cutoffTime_pos hr t) hc _ (Uv.operator_inner_symmetric p) (hGap t ht p)
  let τmax := cutoffTime r₀ (s+δ)
  let D := 1+(Uv.bound+Uv.bound^2*c⁻¹)+(1+Uv.bound*c⁻¹)^2+2*τmax
  have hD₁ : 1 ≤ D := by
    dsimp only [D]
    nlinarith only [Uv.bound_nonneg,mul_nonneg (sq_nonneg Uv.bound) (inv_nonneg.mpr hc.le),
      sq_nonneg (1+Uv.bound*c⁻¹),cutoffTime_pos hr (s+δ)]
  have hD : 0 ≤ D := zero_le_one.trans hD₁
  have hFields (t : ℝ) (ht : t ∈ Metric.ball s δ) (p) :
      ‖ordinaryEffectivePath hm r₀ Uv.operator t p‖ ≤ D ∧ ‖Jv t p‖ ≤ D := by
    have h := effective_fields_norm_le hm (cutoffTime_pos hr t) hc (Uv.operator p) (Uv.operator_inner_symmetric p) (hGap t ht p)
    simp only [ordinaryEffectivePath,Jv,cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr t)]
    have hOp := Uv.operator_norm_le p
    have hB := Uv.bound_nonneg
    have hτ := cutoffTime_pos hr (s+δ)
    constructor
    · refine h.1.trans ((add_le_add hOp (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hOp 2) (inv_nonneg.mpr hc.le))).trans ?_)
      dsimp only [D,τmax]
      nlinarith only [hτ,sq_nonneg (1+Uv.bound*c⁻¹)]
    · refine h.2.trans ((pow_le_pow_left₀ (by positivity)
        (add_le_add_left (mul_le_mul_of_nonneg_right hOp (inv_nonneg.mpr hc.le)) 1) 2).trans ?_)
      dsimp only [D,τmax]
      nlinarith only [hτ,hB,mul_nonneg (sq_nonneg Uv.bound) (inv_nonneg.mpr hc.le)]
  have hHeat (t : ℝ) (ht : t ∈ Metric.ball s δ) : ‖cutoffHeatLog m hr t‖ ≤ D := by
    have hτ := cutoffTime_pos hr t
    have hF : freeHeatSymbol (cutoffTime r₀ t) m ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ.le) hm.le)
    have hTime : cutoffTime r₀ t ≤ τmax := by
      have h := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at h
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [(abs_lt.mp h).2])) (sq_nonneg _)
    refine (norm_smul_le (2*cutoffTime r₀ t) (massiveHeat m (cutoffTime r₀ t) hτ)).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((massiveHeat_norm_le hτ).trans hF) (by positivity)).trans ?_
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_left hTime (by norm_num)).trans ?_
    dsimp only [D]
    nlinarith only [Uv.bound_nonneg,mul_nonneg (sq_nonneg Uv.bound) (inv_nonneg.mpr hc.le),sq_nonneg (1+Uv.bound*c⁻¹)]
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  let G := cutoffGreen m τ hm (cutoffTime_pos hr s)
  have hCut : cutoffGreenLog m hm r₀ s = G := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
  have hForm (mark : Bool) : E mark = fun p =>
      if mark then effectiveMarked G (U.operator p) else effectivePotential G (U.operator p) := by
    funext p
    cases mark
    · change effectivePotential (cutoffGreenLog m hm r₀ s) (U.operator p) = effectivePotential G (U.operator p)
      rw [hCut]
    · change effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator p) = effectiveMarked G (U.operator p)
      rw [hCut]
  have hMeas (mark : Bool) (f : UnitTorusL2) : Measurable (fun p => Ev mark p f) := by
    cases mark
    · exact measurable_ordinaryEffectivePath_apply hm hr Uv.operator Uv.bound_nonneg Uv.operator_norm_le
        Uv.operator_measurable (hUnit s hs) f
    · change Measurable (fun p => effectiveMarked (cutoffGreenLog m hm r₀ s) (Uv.operator p) f)
      rw [hCut]
      exact (Uv.measurable_effectiveAction m τ hm (cutoffTime_pos hr s) f).snd.fst
  have hBnd (mark : Bool) (p) : ‖Ev mark p‖ ≤ D := by
    cases mark
    · exact (hFields s hs p).1
    · exact (hFields s hs p).2
  have hMean (mark : Bool) (x y : UnitTorusL2) :
      (∫ p,kernelPair (Ev mark p) x y ∂μ) = ∫ p,kernelPair (E mark p) x y ∂μ :=
    integral_congr_ae ((hE mark).mono fun _ h => congrArg (fun A => kernelPair A x y) h)
  have hStMean (mark : Bool) (u : UnitTorus) (z : UnitTorus × UnitTorus) :
      (∫ p,physicalHeatSmoothedKernel ht (Ev mark p) (u+z.1,u+z.2) ∂μ) =
        ∫ p,physicalHeatSmoothedKernel ht (Ev mark p) z ∂μ := by
    change (∫ p,kernelPair (Ev mark p) (physicalHeatVector ht (u+z.1)) (physicalHeatVector ht (u+z.2)) ∂μ) =
      ∫ p,kernelPair (Ev mark p) (physicalHeatVector ht z.1) (physicalHeatVector ht z.2) ∂μ
    rw [hMean,hMean,hForm]
    exact physicalEffectiveHeatKernel_mean_translate ht φ W m τ hm (cutoffTime_pos hr s) hB hε strength C L q mark u z
  have hPair (l r : Bool) : physicalHeatCumulant μ ht (![Ev l,Ev r] : Fin 2 → _) =
      physicalHeatCumulant μ ht (![E l,E r] : Fin 2 → _) := by
    apply physicalHeatCumulant_congr_ae
    intro i
    fin_cases i
    · exact hE l
    · exact hE r
  have hSta (l r : Bool) (u : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (![Ev l,Ev r] : Fin 2 → _) ((u+·) ∘ z) =
        physicalHeatCumulant μ ht (![Ev l,Ev r] : Fin 2 → _) z := by
    rw [hPair]
    have hEq : (![E l,E r] : Fin 2 → _) = fun i p =>
        if (![l,r] : Fin 2 → Bool) i then effectiveMarked G (U.operator p) else effectivePotential G (U.operator p) := by
      funext i p
      fin_cases i
      · exact congrFun (hForm l) p
      · exact congrFun (hForm r) p
    rw [hEq]
    exact physicalEffectiveCumulant_translate ht φ W m τ hm (cutoffTime_pos hr s) hB hε strength C L q ![l,r] z u
  have hL := physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m) μ hr hα hα' s hD
    (Ev false) (Ev true) (hMeas false) (hMeas true) (hBnd false) (hBnd true)
    (hSta false true) (hStMean false) (hStMean true)
  have hR := physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m) μ hr hα hα' s hD
    (Ev true) (Ev false) (hMeas true) (hMeas false) (hBnd true) (hBnd false)
    (hSta true false) (hStMean true) (hStMean false)
  have hDerv := marked_tested_cumulant_derivative (I := Fin 1) (p := μ) hm hr hδ Uv.bound_nonneg hD
    Uv.operator Uv.operator_norm_le Uv.operator_measurable hUnit (fun t ht p => (hFields t ht p).1)
    (fun t ht p => (hFields t ht p).2) hHeat 0 (fun _ => e) (fun _ => e)
  dsimp only at hDerv
  simp only [Fin.sum_univ_one,Function.update_self,uvOrderedCumulant_fin_one,if_true] at hDerv
  change HasDerivAt jv (∫ p,kernelPair (Jv s p*H*Vv p + Vv p*H*Jv s p) e e ∂μ) s at hDerv
  have hInt (l r : Bool) : Integrable (fun p => kernelPair (Ev l p*H*Ev r p) e e) μ := by
    have hM (u : UnitTorusL2) : Measurable (fun p => (Ev l p*H*Ev r p) u) :=
      measurable_operator_apply_random (Ev l) (hMeas l) (H.measurable.comp (hMeas r u))
    refine (integrable_const (D*‖H‖*D)).mono' (measurable_kernelPair hM e e).aestronglyMeasurable (.of_forall fun p => ?_)
    have h := kernelPair_norm_le (Ev l p*H*Ev r p) e e
    rw [(torusOperatorFourierBasis 1).orthonormal.norm_eq_one 0,one_mul,mul_one] at h
    exact h.trans ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hBnd l p) (norm_nonneg _)))
      (hBnd r p) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))))
  rw [hjv] at hDerv
  apply hDerv.congr_deriv
  simp only [kernelPair,ContinuousLinearMap.add_apply,inner_add_right]
  change (∫ p,kernelPair (Ev true p*H*Ev false p) e e+kernelPair (Ev false p*H*Ev true p) e e ∂μ) = _
  rw [integral_add (hInt true false) (hInt false true)]
  dsimp only [H] at *
  rw [hL,hR]
  simp only [physicalRelativeCumulant,hPair,hMean,← heatConnectorWeight_zero]
  change _*(j s*a)+_+(_*(a*j s)+_) = _
  simp only [E,Bool.false_eq_true,if_false,if_true,K,F,τ,physicalRelativeCumulant]
  ring

end FixedMass
