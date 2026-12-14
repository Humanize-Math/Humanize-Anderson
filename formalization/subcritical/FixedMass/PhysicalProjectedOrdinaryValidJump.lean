import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalProjectedJumpTransport
import FixedMass.PhysicalAnchoredJumpTransport
import FixedMass.CumulantJumpRate
import FixedMass.PhysicalOrdinaryMarkedCrude
import FixedMass.PhysicalHeatCumulantSymmetry

/-! An actual ordinary screening jump retains its rare-event bound after diagonal projection
when evaluated with the final smoothing radius on both sides. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalProjectedValidJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem exists_physicalProjectedValidOrdinaryJumpAtOutput_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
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
      r ≤ R → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let V₀ := physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false) U₀
      let V₁ := physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false) U₁
      ordinaryCumulantNorm k R (removeCumulantDiagonal (α*R^2)
        (fun x ↦ physicalRelativeCumulant μ₁ t V₁ e x - physicalRelativeCumulant μ₀ t V₀ e x)) ≤
          C*((r/R)^2*(R/r)^(4-2*(k : ℤ)))*L⁻¹^N := by
  obtain ⟨L₀,hL₀,hJump⟩ := exists_physicalScreenedCumulant_weighted_lastJump_inverse_pow
    (P := P) hm hδ hα hA hB hc (by simpa only [Fintype.card_fin] using hk) e N
  obtain ⟨D,hD,hTransport⟩ := physicalRelativeCumulant_projected_jump_scaleTransport hα (2*k-1)
  obtain ⟨Aproj,hAproj,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (L := 1) (n := 2*k-1) hα
  let C := max 1 D*Aproj
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hAproj
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε L R hBclamp hε hR hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hrR hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ V₀ V₁
  let W₀ (i : Fin k) := V₀ i ∘ validScreeningSample
  let W₁ (i : Fin k) := V₁ i ∘ validScreeningSample
  have he₀ {t' : ℝ} (ht' : 0 < t') :
      physicalRelativeCumulant μ₀ ht' W₀ e = physicalRelativeCumulant μ₀ ht' V₀ e := by
    funext x
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q₀ ht' V₀) (Fin.cons 0 x ∘ e)
  have he₁ {t' : ℝ} (ht' : 0 < t') :
      physicalRelativeCumulant μ₁ ht' W₁ e = physicalRelativeCumulant μ₁ ht' V₁ e := by
    funext x
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q ht' V₁) (Fin.cons 0 x ∘ e)
  have hGapA₀ : ∀ᵐ p ∂μ₀, physicalScreeningGapAt m hm hr δ (U₀.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q₀] with p hp
    simpa only [hp,id_eq] using hGap₀ p
  have hGapA₁ : ∀ᵐ p ∂μ₁, physicalScreeningGapAt m hm hr δ (U₁.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q] with p hp
    simpa only [hp,id_eq] using hGap₁ p
  let c₀ := δ/r^2
  have hc₀ : 0 < c₀ := div_pos hδ (sq_pos_of_pos hr)
  let M₀ := U₀.bound+U₀.bound^2*c₀⁻¹
  let M₁ := U₁.bound+U₁.bound^2*c₀⁻¹
  have hM₀ : 0 ≤ M₀ := add_nonneg U₀.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hM₁ : 0 ≤ M₁ := add_nonneg U₁.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  let M := max M₀ M₁
  have hM : 0 ≤ M := hM₀.trans (le_max_left _ _)
  have hB₀ (i : Fin k) (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖W₀ i ω‖ ≤ M := by
    have hh := (effective_fields_norm_le hm (sq_pos_of_pos hr) hc₀ _ (U₀.operator_inner_symmetric (validScreeningSample ω)) (hGap₀ ω)).1
    refine hh.trans ((add_le_add (U₀.operator_norm_le (validScreeningSample ω)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U₀.operator_norm_le (validScreeningSample ω)) 2) (inv_nonneg.mpr hc₀.le))).trans (le_max_left M₀ M₁))
  have hB₁ (i : Fin k) (ω : Ω × (Fin (n+1) → UnitTorusCandidate)) : ‖W₁ i ω‖ ≤ M := by
    have hh := (effective_fields_norm_le hm (sq_pos_of_pos hr) hc₀ _ (U₁.operator_inner_symmetric (validScreeningSample ω)) (hGap₁ ω)).1
    refine hh.trans ((add_le_add (U₁.operator_norm_le (validScreeningSample ω)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U₁.operator_norm_le (validScreeningSample ω)) 2) (inv_nonneg.mpr hc₀.le))).trans (le_max_right M₀ M₁))
  have hV₀ (i : Fin k) (f : UnitTorusL2) : Measurable (fun ω ↦ W₀ i ω f) :=
    (measurable_effectivePotential_total_apply U₀.operator U₀.bound_nonneg U₀.operator_norm_le U₀.operator_measurable
      m (r^2) hm (pow_pos hr 2) f).comp measurable_validScreeningSample
  have hV₁ (i : Fin k) (f : UnitTorusL2) : Measurable (fun ω ↦ W₁ i ω f) :=
    (measurable_effectivePotential_total_apply U₁.operator U₁.bound_nonneg U₁.operator_norm_le U₁.operator_measurable
      m (r^2) hm (pow_pos hr 2) f).comp measurable_validScreeningSample
  have hS₀ {t' : ℝ} (ht' : 0 < t') (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ₀ ht' W₀ ((a+·) ∘ x) = physicalHeatCumulant μ₀ ht' W₀ x := by
    rw [show physicalHeatCumulant μ₀ ht' W₀ = physicalHeatCumulant μ₀ ht' V₀ from physicalHeatCumulant_comp_validScreeningSample P L q₀ ht' V₀]
    exact physicalEffectiveCumulant_translate ht' φ W m (r^2) hm (pow_pos hr 2) hBclamp hε strength counterterm L q₀
      (fun _ : Fin k ↦ false) x a
  have hS₁ {t' : ℝ} (ht' : 0 < t') (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ₁ ht' W₁ ((a+·) ∘ x) = physicalHeatCumulant μ₁ ht' W₁ x := by
    rw [show physicalHeatCumulant μ₁ ht' W₁ = physicalHeatCumulant μ₁ ht' V₁ from
      physicalHeatCumulant_comp_validScreeningSample P L q ht' V₁]
    exact physicalEffectiveCumulant_translate ht' φ W m (r^2) hm (pow_pos hr 2) hBclamp hε strength counterterm L q
      (fun _ : Fin k ↦ false) x a
  let ta := mul_pos hα (sq_pos_of_pos hr)
  have hInit : ordinaryCumulantNorm k r (fun x ↦ physicalRelativeCumulant μ₁ ta W₁ e x -
      physicalRelativeCumulant μ₀ ta W₀ e x) ≤ L⁻¹^N := by
    have hh := hJump φ W hBclamp hε hL strength counterterm q hr₁ hπ hTime hWidth hSmall hΔ hReach hRare
      hGapA₀ hGapA₁ (fun _ : Fin k ↦ false)
    rw [he₀ ta,he₁ ta]
    simpa only [ordinaryCumulantNorm,cumulantScalePower_ordinary k hk] using hh
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  let F (x : Fin (2*k-1) → UnitTorus) := physicalRelativeCumulant μ₁ ta W₁ e x -
    physicalRelativeCumulant μ₀ ta W₀ e x
  obtain ⟨hm₀,B₀,hb₀⟩ := physicalRelativeCumulant_measurable_bounded μ₀ ta hM W₀ e hV₀ hB₀
  obtain ⟨hm₁,B₁,hb₁⟩ := physicalRelativeCumulant_measurable_bounded μ₁ ta hM W₁ e hV₁ hB₁
  have hFI : Integrable F := (integrable_const (B₁+B₀)).mono' (hm₁.sub hm₀).aestronglyMeasurable
    (.of_forall fun x ↦ (norm_sub_le _ _).trans (add_le_add (hb₁ x) (hb₀ x)))
  have hProjected : ordinaryCumulantNorm k r (removeCumulantDiagonal (α*r^2) F) ≤ Aproj*L⁻¹^N :=
    (hProj hr (4-2*(k : ℤ)) F hFI).trans (mul_le_mul_of_nonneg_left hInit hAproj)
  have hEven (x : Fin (2*k-1) → UnitTorus) : F (-x) = F x := by
    have hx : Fin.cons (α := fun _ ↦ UnitTorus) 0 (-x) ∘ e = Neg.neg ∘ (Fin.cons 0 x ∘ e) := by
      funext i
      change Fin.cons (α := fun _ ↦ UnitTorus) 0 (-x) (e i) =
        -(Fin.cons (α := fun _ ↦ UnitTorus) 0 x (e i))
      cases e i using Fin.cases <;> simp only [Fin.cons_zero,neg_zero,Fin.cons_succ,Pi.neg_apply]
    have hRef₀ := physicalEffectiveCumulant_reflect ta φ W m (r^2) hm (pow_pos hr 2)
      hBclamp hε strength counterterm L q₀ (fun _ : Fin k ↦ false) (Fin.cons 0 x ∘ e)
    have hRef₁ := physicalEffectiveCumulant_reflect ta φ W m (r^2) hm (pow_pos hr 2)
      hBclamp hε strength counterterm L q (fun _ : Fin k ↦ false) (Fin.cons 0 x ∘ e)
    change physicalHeatCumulant μ₀ ta V₀ (Neg.neg ∘ (Fin.cons 0 x ∘ e)) =
      physicalHeatCumulant μ₀ ta V₀ (Fin.cons 0 x ∘ e) at hRef₀
    change physicalHeatCumulant μ₁ ta V₁ (Neg.neg ∘ (Fin.cons 0 x ∘ e)) =
      physicalHeatCumulant μ₁ ta V₁ (Fin.cons 0 x ∘ e) at hRef₁
    dsimp only [F]
    rw [he₀ ta,he₁ ta]
    dsimp only [physicalRelativeCumulant]
    rw [hx,hRef₀,hRef₁]
  rw [← he₀ t,← he₁ t]
  rcases hrR.lt_or_eq with hLt | hEq
  · have hb := @hTransport _ _ (Fin k) _ _ _ μ₀ μ₁ _ _ r R M hr hLt hM W₀ W₁ hV₀ hV₁ hB₀ hB₁
      e (4-2*(k : ℤ)) (hS₀ ta) (hS₁ ta) hEven
    refine hb.trans ((mul_le_mul_of_nonneg_left hProjected (by positivity)).trans ?_)
    have hDC : D*Aproj ≤ C := mul_le_mul_of_nonneg_right (le_max_right _ _) hAproj
    have hh := mul_le_mul_of_nonneg_right hDC
      (mul_nonneg (mul_nonneg (sq_nonneg (r/R))
        (zpow_nonneg (div_nonneg hR.le hr.le) (4-2*(k : ℤ)))) hLpow)
    convert hh using 1 <;> ring
  · subst R
    rw [div_self hr.ne',one_pow,one_zpow,mul_one,mul_one]
    exact hProjected.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hAproj (le_max_left _ _)) hLpow)

end FixedMass

