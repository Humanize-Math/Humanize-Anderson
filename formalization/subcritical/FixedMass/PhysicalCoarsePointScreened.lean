import FixedMass.PhysicalCoarsePointTail
import FixedMass.PhysicalCoarsePointClipRate
import FixedMass.PhysicalCoarsePointTranslation

/-! Uniform weighted point concentration of the genuine centered
screened linear contribution, with no cutoff on the tested endpoints. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem eventually_forall_of_all_choices {I J : Type*} [Nonempty J] {l : Filter I}
    {φ : I → J → Prop} (h : ∀ y : I → J, ∀ᶠ i in l, φ i (y i)) :
    ∀ᶠ i in l, ∀ y, φ i y := by
  classical
  let bad (i : I) := if hp : ∃ y, ¬φ i y then Classical.choose hp else Classical.choice inferInstance
  filter_upwards [h bad] with i hi y
  by_contra hn
  have hp : ∃ y, ¬φ i y := ⟨y,hn⟩
  have hb : bad i = Classical.choose hp := dif_pos hp
  exact Classical.choose_spec hp (hb ▸ hi)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_measure_physicalWeightedScreenedLinearPoint_tail_uniform
    {mass δ α strength H C₀ D : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hk₀ : 1 ≤ k₀) :
    ∃ c > 0, ∀
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (hPeriod : ∀ᶠ i in l, 2*Real.sqrt (4*α) ≤ 1/r i)
    (hCut : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius),
      ∀ {c₀ : ℝ} (_ : 0 < c₀),
    let ρ (i : I) := (L i)^(-20:ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let hαt (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (hαt i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalTestedCovariance (μ i) (X i) (X i)‖ ≤ C₀) →
    ∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ D*(1+|Real.log (z i)|) →
      let Z := centeredKernelStatistic (μ i) (fun ω ↦
        (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel
          (mul_pos hα (sq_pos_of_pos (hr i))) (V i ω) (x,y)).re)
      (μ i).real {ω | z i/4 < |Z ω|} ≤ 2*Real.exp (-(c*L i*(z i)^2)) := by
  have hα₀ : 0 < α/2 := div_pos hα (by norm_num)
  obtain ⟨c,hc,hTailUniform⟩ := exists_eventually_measure_physicalClippedPointHeatTensor_tail_uniform
    hMass hδ hα hstrength hH hC₀ hα₀ hα hk₀
  refine ⟨c,hc,?_⟩
  intro Ω _ P _ I l φ W L r ε B C z hL₀ hL hr hB hScales hPeriod hCut N q
  let d (i : I) := (L i)^(-20:ℝ)
  let s (i : I) := max (α/2) (α*(1-(d i)^2))
  have hs (i : I) : 0 < s i := hα₀.trans_le (le_max_left _ _)
  have hTime : ∀ i, s i ∈ Icc (α/2) α :=
    fun i ↦ ⟨le_max_left _ _,max_le (by linarith only [hα]) 
      (mul_le_of_le_one_right hα.le (sub_le_self _ (sq_nonneg _)))⟩
  obtain ⟨M,γ,hM,hγ,hError⟩ := exists_abs_physicalClippedPointHeatTensor_error hMass hδ hα
  obtain ⟨J,hJ,hMag⟩ := exists_physicalHeatKernel_magnitude hMass hδ hα
  intro c₀ hc₀ ρ hρ μ U V hαt X hReach hGap hRough hCov
  have hTail' : ∀ᶠ i in l, ∀ y : UnitTorus,
      let ψ := physicalClippedPointHeatTensor (hr i) (hs i) (hs i) y
      let Z := centeredKernelStatistic (μ i) (physicalFullKernelCellPairing (hαt i) (V i) ψ univ)
      (μ i).real {ω | z i/8 ≤ |Z ω|} ≤ 2*Real.exp (-(c*L i*(z i)^2)) := by
    apply eventually_forall_of_all_choices
    intro y
    exact hTailUniform φ W L r ε B C z hL₀ hL hr hB hScales hPeriod N q
      hc₀ s s hs hs (Eventually.of_forall (fun i ↦ ⟨hTime i,hTime i⟩)) y hReach hGap hRough hCov
  have hRatio := (tendsto_rpow_neg_atTop (show (0:ℝ) < 20 by norm_num)).comp hL
  have hPi := (hRatio.const_mul (2*Real.pi)).eventually_le_const
    (by rw [mul_zero]; norm_num : (2*Real.pi)*0 < 1)
  have hSmall := ((hRatio.pow 2).const_mul (4*α)).eventually_le_const
    (by rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]; norm_num : (4*α)*0^2 < 1)
  have hEarly := (hRatio.pow 2).eventually_le_const
    (by rw [zero_pow (by decide : (2:ℕ) ≠ 0)]; norm_num : (0:ℝ)^2 < 1/2)
  filter_upwards [hTail',hScales,hCut,hGap,hPi,hSmall,hEarly,
    hRatio.eventually_le_const (show (0:ℝ) < 1 from zero_lt_one),
    hL.eventually (eventually_physicalClippedPointHeatTensor_error_le hD hM hγ hstrength)] with
      i hiTail hi hiCut hiGap hiPi hiSmall hiEarly hiRatio hiErr
  intro x y hSep
  let w := y-x
  let p := mul_pos hα (sq_pos_of_pos (hr i))
  let Y (x y : UnitTorus) (ω : Ω × (Fin (N i) → UnitTorusCandidate)) :=
    (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel p (V i ω) (x,y)).re
  let ψ := physicalClippedPointHeatTensor (hr i) (hs i) (hs i) w
  let G := physicalFullKernelCellPairing (hαt i) (V i) ψ univ
  letI : IsProbabilityMeasure (μ i) := physicalScreeningProductLaw_isProbabilityMeasure P (L i) (q i)
  have hmeas (f : UnitTorusL2) : Measurable (fun ω ↦ V i ω f) :=
    ((U i).measurable_effectiveAction mass ((ρ i)^2) hMass (pow_pos (hρ i) 2) f).fst
  have hρ' : ρ i ≤ d i := mul_le_of_le_one_right (Real.rpow_nonneg (hL₀ i).le _) hi.1
  have hρ₁ : ρ i ≤ 1 := hρ'.trans hiRatio
  have hπρ : 2*Real.pi*ρ i ≤ 1 := (mul_le_mul_of_nonneg_left hρ' (by positivity)).trans hiPi
  have hStep : 4*(α*(ρ i)^2) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hρ i).le hρ' 2)
      (show 0 ≤ 4*α by positivity)).trans hiSmall
  have hG : Integrable G (μ i) :=
    (integrable_and_exp_centered_physicalFullKernelCellPairing (hαt i) (V i) hmeas ψ
      (B := J*(ρ i)⁻¹^6) (hiGap.mono (fun ω hω u v ↦ (hMag (hρ i) hρ₁ hπρ hStep (U i) ω hω u v).1))).1
  have hY : Measurable (Y 0 w) :=
    (Complex.continuous_re.measurable.comp
      ((innerSL ℂ (physicalHeatVector p 0)).measurable.comp (hmeas (physicalHeatVector p w)))).const_mul _
  have hDist : dist x y = ‖w‖ := by rw [dist_comm,dist_eq_norm]
  have hDiff : ∀ᵐ ω ∂(μ i), |Y 0 w ω-G ω| ≤ z i/16 := by
    filter_upwards [hiGap] with ω hω
    have h := hError (hr i) (hρ i) (hs i) hρ₁ hπρ hStep (U i) ω hω w
    have hTimeEq : (r i)^2*s i+α*(ρ i)^2 = α*(r i)^2 := by
      have hθ : α/2 ≤ α*(1-(d i)^2) := by
        change (d i)^2 ≤ 1/2 at hiEarly
        have h₀ : 1/2 ≤ 1-(d i)^2 := by linarith only [hiEarly]
        exact (show α/2 = α*(1/2) by ring).trans_le (mul_le_mul_of_nonneg_left h₀ hα.le)
      dsimp only [s,ρ]
      change (r i)^2*max (α/2) (α*(1-(d i)^2))+α*(d i*r i)^2 = _
      rw [max_eq_right hθ]
      ring
    have hEq := physicalHeatSmoothedKernel_congr_time
      (add_pos (mul_pos (sq_pos_of_pos (hr i)) (hs i)) (hαt i)) p hTimeEq (V i ω) 0 w
    have hR : r i/ρ i = (d i)⁻¹ := by
      change r i/(d i*r i) = _
      have hd : d i ≠ 0 := (Real.rpow_pos_of_pos (hL₀ i) _).ne'
      field_simp [hd,(hr i).ne']
      ring
    dsimp only at h
    rw [hR] at h
    refine LE.le.trans ?_ (hiErr hk₀ hiCut hi.2.2.2 (div_nonneg (norm_nonneg _) (hr i).le) (hDist ▸ hSep))
    change |(r i)^6*(1+dist 0 w/r i)^16*(physicalHeatSmoothedKernel p (V i ω) (0,w)).re-G ω| ≤ _
    rw [show dist 0 w = ‖w‖ by rw [dist_eq_norm,zero_sub,norm_neg],← hEq]
    exact h
  have hTrans := measureReal_centered_physicalWeightedPoint_translate hMass (hr i) (hρ i) p
    (hB i) hi.2.1 φ W strength (C i) (L i) (q i) x y (z i/4)
  change (μ i).real {ω | z i/4 < |centeredKernelStatistic (μ i) (Y x y) ω|} ≤ _
  rw [hTrans]
  have hComp := measureReal_centeredKernelStatistic_abs_gt_le_of_ae_approx hY hG hDiff
  rw [show 4*(z i/16) = z i/4 by ring, show 2*(z i/16) = z i/8 by ring] at hComp
  exact hComp.trans (hiTail w)

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3000 in
theorem exists_eventually_measure_physicalWeightedScreenedLinearPoint_tail
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {I : Type*} {l : Filter I} {mass δ α strength H C₀ D : ℝ} {k₀ : ℕ}
    (hMass : 0 < mass) (hδ : 0 < δ) (hα : 0 < α) (hstrength : 0 < strength)
    (hH : 0 ≤ H) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hk₀ : 1 ≤ k₀)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (L r ε B C z : I → ℝ) (hL₀ : ∀ i, 0 < L i) (hL : Tendsto L l atTop)
    (hr : ∀ i, 0 < r i) (hB : ∀ i, 0 ≤ B i)
    (hScales : ∀ᶠ i in l, r i ≤ 1 ∧ 0 < ε i ∧ 0 < z i ∧ z i ≤ 1)
    (hPeriod : ∀ᶠ i in l, 2*Real.sqrt (4*α) ≤ 1/r i)
    (hCut : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i)
    (N : I → ℕ) (q : ∀ i, Fin (N i) → ScreeningRadius) :
    ∃ c > 0, ∀ {c₀ : ℝ} (_ : 0 < c₀),
    let ρ (i : I) := (L i)^(-20:ℝ)*r i
    let hρ (i : I) : 0 < ρ i := mul_pos (Real.rpow_pos_of_pos (hL₀ i) _) (hr i)
    let μ (i : I) := physicalScreeningProductLaw P (L i) (q i)
    let U (i : I) := physicalScreeningOnProduct mass hMass
      (clampedScreeningInitial (hB i) strength (ε i) (C i) (φ.sample W (ε i)) (φ.measurable_sample W (ε i))) (q i)
    let V (i : I) := fun p ↦ effectivePotential (cutoffGreen mass ((ρ i)^2) hMass (pow_pos (hρ i) 2)) ((U i).operator p)
    let hαt (i : I) := mul_pos hα (sq_pos_of_pos (hρ i))
    let X (i : I) (p : Ω × (Fin (N i) → UnitTorusCandidate)) :=
      kernelPair (V i p) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
    (∀ᶠ i in l, screeningScheduleInputReach (q i)+ε i*φ.radius ≤ H*ρ i) →
    (∀ᶠ i in l, ∀ᵐ p ∂(μ i), physicalScreeningGapAt mass hMass (hρ i) δ ((U i).operator p)) →
    (∀ᶠ i in l, ∀ x : UnitTorus,
      (μ i) (physicalRoughKernelGood (hαt i) (ρ i) (roughThreshold strength (L i) k₀) (V i) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c₀*(L i)*(roughThreshold strength (L i) k₀)^2)))) →
    (∀ᶠ i in l, ‖(L i:ℂ)*physicalTestedCovariance (μ i) (X i) (X i)‖ ≤ C₀) →
    ∀ᶠ i in l, ∀ x y : UnitTorus, dist x y/r i ≤ D*(1+|Real.log (z i)|) →
      let Z := centeredKernelStatistic (μ i) (fun ω ↦
        (r i)^6*(1+dist x y/r i)^16*(physicalHeatSmoothedKernel
          (mul_pos hα (sq_pos_of_pos (hr i))) (V i ω) (x,y)).re)
      (μ i).real {ω | z i/4 < |Z ω|} ≤ 2*Real.exp (-(c*L i*(z i)^2)) := by
  obtain ⟨c,hc,h⟩ := exists_eventually_measure_physicalWeightedScreenedLinearPoint_tail_uniform
    hMass hδ hα hstrength hH hC₀ hD hk₀
  exact ⟨c,hc,h φ W L r ε B C z hL₀ hL hr hB hScales hPeriod hCut N q⟩

end FixedMass
