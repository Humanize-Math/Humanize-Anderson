import FixedMass.PhysicalValidCumulantJump
import FixedMass.PhysicalOrdinaryValidJumpAtOutput
import FixedMass.PhysicalValidCovarianceMass
import FixedMass.PhysicalMarkedZeroModeScheduleJump
import FixedMass.PhysicalMarkedMixedDefectJump
import FixedMass.ThirdDefectJump
import FixedMass.NonlinearRareSupportMoments
import FixedMass.ScreeningEnergyLaw

/-! The mixed marked defect jump at the common observation heat
for one actual screening insertion. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedMixedJumpMask (i : Fin 2) : Bool := decide (i.val=0)

theorem cumulantScalePower_markedCovariance : cumulantScalePower 3 physicalMarkedMixedJumpMask = -2 := by decide

set_option maxHeartbeats 1300000 in
theorem integrable_physicalMarkedMixedCovariance_of_validGap
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r t δ : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 < t) (hδ : 0 < δ)
    {n : ℕ} (L : ℝ) (U₀ : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius)
    (hGap : ∀ p, physicalScreeningGapAt m hm hr δ
      ((physicalScreeningOnProduct m hm U₀ q).operator (validScreeningSample p))) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm U₀ q
    let S := physicalScreenedCumulantOperatorSlots hm hr physicalMarkedMixedJumpMask U
    Integrable (physicalRelativeCumulant μ ht S coarseCovarianceOrder) := by
  intro μ U S
  let W (i : Fin 2) := S i ∘ validScreeningSample
  let c := δ/r^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let D := U.bound+U.bound^2*c⁻¹+(1+U.bound*c⁻¹)^2
  have hD : 0 ≤ D := by dsimp only [D]; have := U.bound_nonneg; positivity
  have hW (i : Fin 2) (f : UnitTorusL2) : Measurable (fun ω => W i ω f) :=
    (measurable_physicalScreenedCumulantOperatorSlots_apply hm hr physicalMarkedMixedJumpMask U i f).comp
      measurable_validScreeningSample
  have hWB (i : Fin 2) (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖W i ω‖ ≤ D := by
    let p := validScreeningSample ω
    have h := effective_fields_norm_le hm (pow_pos hr 2) hc (U.operator p)
      (U.operator_inner_symmetric p) (hGap ω)
    have hU := U.operator_norm_le p
    have hU₀ := U.bound_nonneg
    cases hi : physicalMarkedMixedJumpMask i
    · simp only [W,Function.comp_apply,S,physicalScreenedCumulantOperatorSlots,hi,Bool.false_eq_true,if_false]
      exact (h.1.trans (add_le_add hU (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hU 2) (inv_nonneg.mpr hc.le)))).trans (le_add_of_nonneg_right (sq_nonneg _))
    · simp only [W,Function.comp_apply,S,physicalScreenedCumulantOperatorSlots,hi,if_true]
      exact (h.2.trans (pow_le_pow_left₀ (by positivity) (add_le_add_left (mul_le_mul_of_nonneg_right hU
        (inv_nonneg.mpr hc.le)) _) 2)).trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨hM,B,hB⟩ := physicalRelativeCumulant_measurable_bounded μ ht hD W coarseCovarianceOrder hW hWB
  have hEq : physicalRelativeCumulant μ ht W coarseCovarianceOrder =
      physicalRelativeCumulant μ ht S coarseCovarianceOrder := by
    funext z
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q ht S) (Fin.cons 0 z ∘ coarseCovarianceOrder)
  rw [← hEq]
  exact (integrable_const B).mono' hM.aestronglyMeasurable (.of_forall hB)

set_option maxHeartbeats 3100000 in
theorem exists_physicalMarkedMixedDefectValidJump_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c M J : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B)
    (hc : 0 < c) (hM : 0 ≤ M) (hJ : 0 ≤ J) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε L R : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hR : 0 < R),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let t := mul_pos hα (sq_pos_of_pos hR)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L q₀
      let μ₁ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ R → r ≤ 1/2 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let e := torusOperatorMode 1 (0:Grid 4)
      let b₀ := physicalArityFullMass μ₀ t (effectivePotential K ∘ U₀.operator) 2
      let b₁ := physicalArityFullMass μ₁ t (effectivePotential K ∘ U₁.operator) 2
      let j₀ := ∫ ω,kernelPair (effectiveMarked K (U₀.operator ω)) e e ∂μ₀
      let j₁ := ∫ ω,kernelPair (effectiveMarked K (U₁.operator ω)) e e ∂μ₁
      let S₀ := physicalScreenedCumulantOperatorSlots hm hr physicalMarkedMixedJumpMask U₀
      let S₁ := physicalScreenedCumulantOperatorSlots hm hr physicalMarkedMixedJumpMask U₁
      let F₀ := physicalRelativeCumulant μ₀ t S₀ coarseCovarianceOrder
      let F₁ := physicalRelativeCumulant μ₁ t S₁ coarseCovarianceOrder
      let W := physicalMarkedMixedTreeFixedHeat true (α*R^2) (r^2)
      ‖b₀‖ ≤ M → ‖j₁‖ ≤ J →
      scaledCumulantNorm (-2) R (fun z => (F₁ z-b₁*j₁*W z)-(F₀ z-b₀*j₀*W z)) ≤ C*L⁻¹^N ∧
      ‖j₁-j₀‖ ≤ C*L⁻¹^N := by
  obtain ⟨C₂,L₂,hC₂,hL₂,hJump₂⟩ := exists_physicalOrdinaryValidJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc (k := 2) le_rfl coarseCovarianceOrder N
  obtain ⟨C₃,L₃,hC₃,hL₃,hJump₃⟩ := exists_physicalValidCumulantJumpAtOutput_le (P := P)
    hm hδ hα hA hB hc (k := 2) (by decide) coarseCovarianceOrder N physicalMarkedMixedJumpMask
  obtain ⟨Cj,hCj,hJumpj⟩ := exists_norm_physicalMarkedZeroMode_prefix_jump_le hm hδ hα hB hc
  obtain ⟨D,hD,hJump⟩ := exists_physicalMarkedMixedDefect_jump_norm_le hα
  let d := min (c/2) 1
  have hd : 0 < d := lt_min (by positivity) zero_lt_one
  let K := Cj*((N:ℝ)/d)^N
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := C₃+D*(C₂*J+M*K)+K
  refine ⟨C,max L₂ L₃,by dsimp only [C]; positivity,hL₂.trans (le_max_left _ _),?_⟩
  intro n φ W Bclamp ε L R hBclamp hε hR hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hrR hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ G e b₀ b₁ j₀ j₁ S₀ S₁ F₀ F₁ T hMb hJb
  have hL₂' := (le_max_left L₂ L₃).trans hL
  have hL₃' := (le_max_right L₂ L₃).trans hL
  have hL₁ := hL₂.trans hL₂'
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr hL₀.le) _
  have hr₁' : r ≤ 1 := hr₁.trans (by norm_num)
  have h₂ := hJump₂ φ W hBclamp hε hR hL₂' strength counterterm q hrR hr₁' hπ hTime hWidth hSmall
    hΔ hReach hRare hGap₀ hGap₁
  have h₃ := hJump₃ φ W hBclamp hε hR hL₃' strength counterterm q hrR hr₁' hπ hTime hWidth hSmall
    hΔ hReach hRare hGap₀ hGap₁
  change scaledCumulantNorm (cumulantScalePower 3 physicalMarkedMixedJumpMask) R
    (fun z => F₁ z-F₀ z) ≤ C₃*(R/r)^(cumulantScalePower 3 physicalMarkedMixedJumpMask)*L⁻¹^N at h₃
  rw [cumulantScalePower_markedCovariance,zpow_neg,zpow_ofNat,← inv_pow,inv_div] at h₃
  let Z₀ := physicalRelativeCumulant μ₀ t (fun _ : Fin 2 ↦ effectivePotential G ∘ U₀.operator) coarseCovarianceOrder
  let Z₁ := physicalRelativeCumulant μ₁ t (fun _ : Fin 2 ↦ effectivePotential G ∘ U₁.operator) coarseCovarianceOrder
  have hZ₀ : Integrable Z₀ := h₂.1
  have hZ₁ : Integrable Z₁ := h₂.2.1
  have hB₀ : (∫ z,Z₀ z) = b₀ :=
    integral_physicalRelativeCovariance_eq_arityFullMass_of_validGap φ W hm hr t hδ
      hBclamp hε strength counterterm L q₀ hGap₀
  have hB₁ : (∫ z,Z₁ z) = b₁ :=
    integral_physicalRelativeCovariance_eq_arityFullMass_of_validGap φ W hm hr t hδ
      hBclamp hε strength counterterm L q hGap₁
  have hbd := ordinaryCumulantNorm_two_integral_le hR (hZ₁.sub hZ₀)
  change ‖∫ z,Z₁ z-Z₀ z‖ ≤ ordinaryCumulantNorm 2 R (fun z ↦ Z₁ z-Z₀ z) at hbd
  rw [integral_sub hZ₁ hZ₀,hB₀,hB₁] at hbd
  have hb : ‖b₁-b₀‖ ≤ C₂*L⁻¹^N := hbd.trans h₂.2.2.1
  have hA₀ : ∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q₀] with p hp
    simpa only [hp,id_eq] using hGap₀ p
  have hA₁ : ∀ᵐ p ∂μ₁, physicalScreeningGapAt m hm hr δ (U₁.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q] with p hp
    simpa only [hp,id_eq] using hGap₁ p
  have hRareAll (x : UnitTorus) :
      μ₀ {p | screeningEnergy m hm Q U₀ p x < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) :=
    (measure_physicalScreeningEnergy_lt_eq φ W m hm hBclamp hε strength counterterm L q₀
      Q x 0 (5*Q.delta)).le.trans hRare
  have hj : ‖j₁-j₀‖ ≤ Cj*Real.exp (-(d*L)) :=
    hJumpj P U q hL₁ hWidth hSmall hΔ hr₁ hπ hTime hRareAll hA₀ hA₁
  have hj' : ‖j₁-j₀‖ ≤ K*L⁻¹^N := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simpa only [K,hN,Nat.cast_zero,pow_zero,mul_one] using
        hj.trans (mul_le_of_le_one_right hCj (Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hd.le hL₀.le))))
    · have hExp := exp_neg_mul_le_nat_ratio_pow (p := N) (mul_pos hd hL₀) hN
      exact hj.trans ((mul_le_mul_of_nonneg_left hExp hCj).trans_eq (by
        dsimp only [K]
        rw [div_mul_eq_div_div,div_eq_mul_inv (N:ℝ) d,div_eq_mul_inv,mul_pow]
        ring))
  have hF₀ : Integrable F₀ :=
    integrable_physicalMarkedMixedCovariance_of_validGap hm hr t hδ L U q₀ hGap₀
  have hF₁ : Integrable F₁ :=
    integrable_physicalMarkedMixedCovariance_of_validGap hm hr t hδ L U q hGap₁
  have hQ : (r/R)^2 ≤ 1 :=
    (pow_le_pow_left₀ (div_nonneg hr.le hR.le) ((div_le_one hR).mpr hrR) 2).trans_eq (by norm_num)
  have hJ' := hJump hr hrR F₀ F₁ hF₀ hF₁ b₀ b₁ j₀ j₁
  change scaledCumulantNorm (-2) R (fun z => (F₁ z-b₁*j₁*T z)-(F₀ z-b₀*j₀*T z)) ≤ _ at hJ'
  have hC₀ : C₃+D*(C₂*J+M*K) ≤ C := le_add_of_nonneg_right hK
  have hC₁ : K ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨?_,hj'.trans (mul_le_mul_of_nonneg_right hC₁ hLpow)⟩
  refine hJ'.trans ((add_le_add (h₃.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₃ hQ) hLpow))
    (mul_le_mul (mul_le_of_le_one_right hD hQ) (add_le_add
      (mul_le_mul hb hJb (norm_nonneg _) (mul_nonneg hC₂ hLpow))
      (mul_le_mul hMb hj' (norm_nonneg _) hM)) (by positivity) hD)).trans ?_)
  exact (show _ = (C₃+D*(C₂*J+M*K))*L⁻¹^N by ring).le.trans
    (mul_le_mul_of_nonneg_right hC₀ hLpow)

end FixedMass
