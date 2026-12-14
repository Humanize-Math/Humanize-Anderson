import FixedMass.PhysicalCumulantValidMarks
import FixedMass.PhysicalCumulantJumpTransport
import FixedMass.PhysicalAnchoredJumpTransport
import FixedMass.CumulantJumpRate
import FixedMass.PhysicalOrdinaryMarkedCrude
import FixedMass.PhysicalHeatCumulantSymmetry

/-! An actual ordinary screening jump retains its rare-event bound at the final common heat radius
when evaluated with the final smoothing radius on both sides. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalOrdinaryValidJumpUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
private theorem exists_physicalOrdinaryValidJumpAtOutput_of_transport_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk₀ : 0 < k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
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
      r ≤ R → (r < R → 2 ≤ k) → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let V₀ := physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false) U₀
      let V₁ := physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false) U₁
      let F (z : Fin (2*k-1) → UnitTorus) := physicalRelativeCumulant μ₁ t V₁ e z -
        physicalRelativeCumulant μ₀ t V₀ e z
      Integrable (physicalRelativeCumulant μ₀ t V₀ e) ∧ Integrable (physicalRelativeCumulant μ₁ t V₁ e) ∧
      ordinaryCumulantNorm k R F ≤ C*L⁻¹^N ∧ aritySpatialScale R k * endpointAnchoredNorm R 8
        (fun x ↦ physicalHeatCumulant μ₁ t V₁ x - physicalHeatCumulant μ₀ t V₀ x) ≤
          ENNReal.ofReal (C * L⁻¹^N) := by
  obtain ⟨L₀,hL₀,hJump⟩ := exists_physicalScreenedCumulant_weighted_lastJump_inverse_pow
    (P := P) hm hδ hα hA hB hc (by simpa only [Fintype.card_fin] using hk₀) e N
  obtain ⟨D,hD,hTransport⟩ := physicalRelativeCumulant_jump_scaleTransport hα (2*k-1)
  let C := max 1 D
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε L R hBclamp hε hR hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hrR hkFar hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ V₀ V₁ F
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
    simpa only [ordinaryCumulantNorm,cumulantScalePower_ordinary k hk₀] using hh
  have hRaw₀ : physicalHeatCumulant μ₀ t W₀ = physicalHeatCumulant μ₀ t V₀ :=
    physicalHeatCumulant_comp_validScreeningSample P L q₀ t V₀
  have hRaw₁ : physicalHeatCumulant μ₁ t W₁ = physicalHeatCumulant μ₁ t V₁ :=
    physicalHeatCumulant_comp_validScreeningSample P L q t V₁
  have hEq : aritySpatialScale R k * endpointAnchoredNorm R 8
      (fun x ↦ physicalHeatCumulant μ₁ t V₁ x - physicalHeatCumulant μ₀ t V₀ x) =
      ENNReal.ofReal (ordinaryCumulantNorm k R F) := by
    rw [← hRaw₀,← hRaw₁,physicalHeatCumulant_jump_anchoredNorm_eq μ₀ μ₁ t hR hM k e W₀ W₁
      hV₀ hV₁ hB₀ hB₁ (hS₀ t) (hS₁ t),he₀ t,he₁ t]
  obtain ⟨hm₀,A₀,hA₀⟩ := physicalRelativeCumulant_measurable_bounded μ₀ t hM W₀ e hV₀ hB₀
  obtain ⟨hm₁,A₁,hA₁⟩ := physicalRelativeCumulant_measurable_bounded μ₁ t hM W₁ e hV₁ hB₁
  have hI₀ : Integrable (physicalRelativeCumulant μ₀ t V₀ e) :=
    he₀ t ▸ (integrable_const A₀).mono' hm₀.aestronglyMeasurable (.of_forall hA₀)
  have hI₁ : Integrable (physicalRelativeCumulant μ₁ t V₁ e) :=
    he₁ t ▸ (integrable_const A₁).mono' hm₁.aestronglyMeasurable (.of_forall hA₁)
  refine ⟨hI₀,hI₁,?_⟩
  have hLpow : 0 ≤ L⁻¹^N := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hL₀.trans hL))) _
  have hNorm : ordinaryCumulantNorm k R F ≤ C*L⁻¹^N := by
    dsimp only [F]
    rw [← he₀ t,← he₁ t]
    rcases hrR.lt_or_eq with hLt | hRr
    · have hb := @hTransport _ _ (Fin k) _ _ _ μ₀ μ₁ _ _ r R M hr hLt hM W₀ W₁ hV₀ hV₁ hB₀ hB₁
        e (4-2*(k : ℤ)) (hS₀ ta) (hS₁ ta)
      refine hb.trans ((mul_le_mul_of_nonneg_left hInit (by positivity)).trans ?_)
      have hk := hkFar hLt
      have hp : (4-2*(k : ℤ)) ≤ 0 := by omega
      have hRr' : 1 ≤ R/r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hLt.le)
      have hPow : (R/r)^(4-2*(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hRr' hp
      have hD' : D*(R/r)^(4-2*(k : ℤ)) ≤ C := (mul_le_of_le_one_right hD hPow).trans (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right hD' hLpow
    · subst R
      exact hInit.trans (le_mul_of_one_le_left hLpow (le_max_left _ _))
  exact ⟨hNorm,hEq.le.trans (ENNReal.ofReal_le_ofReal hNorm)⟩

set_option maxHeartbeats 850000 in
theorem exists_physicalOrdinaryValidJumpAtOutput_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk : 2 ≤ k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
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
      let F (z : Fin (2*k-1) → UnitTorus) := physicalRelativeCumulant μ₁ t V₁ e z -
        physicalRelativeCumulant μ₀ t V₀ e z
      Integrable (physicalRelativeCumulant μ₀ t V₀ e) ∧ Integrable (physicalRelativeCumulant μ₁ t V₁ e) ∧
      ordinaryCumulantNorm k R F ≤ C*L⁻¹^N ∧ aritySpatialScale R k * endpointAnchoredNorm R 8
        (fun x ↦ physicalHeatCumulant μ₁ t V₁ x - physicalHeatCumulant μ₀ t V₀ x) ≤
          ENNReal.ofReal (C * L⁻¹^N) := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalOrdinaryValidJumpAtOutput_of_transport_le (P := P)
    hm hδ hα hA hB hc (k := k) (by omega) e N
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε L R hBclamp hε hR hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁ hrR
  exact h φ W hBclamp hε hR hL strength counterterm q hrR (fun _ ↦ hk)

set_option maxHeartbeats 850000 in
theorem exists_physicalOrdinaryValidJumpAtRadius_le {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A B c : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hB : 16 ≤ B) (hc : 0 < c)
    {k : ℕ} (hk : 0 < k) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) (N : ℕ) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Bclamp ε L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε),
      L₀ ≤ L → ∀ (strength counterterm : ℝ) (q : Fin (n+1) → ScreeningRadius),
      let Q := q (Fin.last n)
      let r := Q.radius
      let hr := Q.radius_pos
      let t := mul_pos hα (sq_pos_of_pos hr)
      let q₀ := q ∘ Fin.castSucc
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ₀ := physicalScreeningProductLaw P L q₀
      let μ₁ := physicalScreeningProductLaw P L q
      let U₀ := physicalScreeningOnProduct m hm U q₀
      let U₁ := physicalScreeningOnProduct m hm U q
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      μ₀ {p | screeningEnergy m hm Q U₀ p 0 < 5*Q.delta} ≤ ENNReal.ofReal (Real.exp (-(c*L))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₀.operator (validScreeningSample p))) →
      (∀ p, physicalScreeningGapAt m hm hr δ (U₁.operator (validScreeningSample p))) →
      let V₀ := physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false) U₀
      let V₁ := physicalScreenedCumulantOperatorSlots hm hr (fun _ : Fin k ↦ false) U₁
      let F (z : Fin (2*k-1) → UnitTorus) := physicalRelativeCumulant μ₁ t V₁ e z -
        physicalRelativeCumulant μ₀ t V₀ e z
      Integrable (physicalRelativeCumulant μ₀ t V₀ e) ∧ Integrable (physicalRelativeCumulant μ₁ t V₁ e) ∧
      ordinaryCumulantNorm k r F ≤ C*L⁻¹^N := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalOrdinaryValidJumpAtOutput_of_transport_le (P := P)
    hm hδ hα hA hB hc hk e N
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε L hBclamp hε hL strength counterterm q Q r hr t q₀ U μ₀ μ₁ U₀ U₁
    hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁ V₀ V₁ F
  have hh := h φ W hBclamp hε hr hL strength counterterm q le_rfl (fun hlt ↦ (lt_irrefl _ hlt).elim)
    hr₁ hπ hTime hWidth hSmall hΔ hReach hRare hGap₀ hGap₁
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

end FixedMass
