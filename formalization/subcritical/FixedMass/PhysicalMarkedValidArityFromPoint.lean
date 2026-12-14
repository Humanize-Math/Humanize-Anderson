import FixedMass.PhysicalMarkedCumulantFromPoint
import FixedMass.PhysicalMarkedCovarianceArity
import FixedMass.PhysicalMarkedValidStationarity
import FixedMass.PhysicalMeanPieceContinuity

/-! Marked arity control for the same valid physical law used by the
logarithmic ordinary and marked evolution. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance physicalMarkedValidArityUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem physicalMarkedArityProfile_valid_eq_anchored
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r t δ ε B : ℝ} (hm : 0 < m) (hr : 0 < r) (ht : 0 < t)
    (hδ : 0 < δ) (hε : 0 < ε) (hB : 0 ≤ B)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
    {k d : ℕ} (i : Fin k) (e : Fin k × Bool ≃ Fin (d+1)) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm U₀ q
    let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
    let V := effectivePotential K ∘ U.operator
    let J := effectiveMarked K ∘ U.operator
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    physicalMarkedArityProfile μ ht V J r 8 k =
      ENNReal.ofReal (scaledCumulantNorm (2-2*(k:ℤ)) r
        (physicalRelativeCumulant μ ht (physicalOneMarkedSlots V J i) e)) := by
  intro μ U₀ U K V J hGap
  let c := δ/r^2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  let M := U.bound+U.bound^2*c⁻¹+(1+U.bound*c⁻¹)^2
  have hM : 0 ≤ M := by
    dsimp only [M]
    exact add_nonneg (add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le))) (sq_nonneg _)
  have hV (f : UnitTorusL2) : Measurable (fun ω => V ω f) :=
    (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) :=
    (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst
  have hVb (ω) : ‖V ω‖ ≤ M := by
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc _ (U.operator_inner_symmetric ω) (hGap ω)).1
    refine h.trans ((add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) 2) (inv_nonneg.mpr hc.le))).trans ?_)
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hJb (ω) : ‖J ω‖ ≤ M := by
    have h := (effective_fields_norm_le hm (pow_pos hr 2) hc _ (U.operator_inner_symmetric ω) (hGap ω)).2
    refine h.trans ((pow_le_pow_left₀ (by dsimp only [c]; positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right (U.operator_norm_le ω) (inv_nonneg.mpr hc.le)) _) 2).trans ?_)
    exact le_add_of_nonneg_left (add_nonneg U.bound_nonneg
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc.le)))
  have hS (a : UnitTorus) (x : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (physicalOneMarkedSlots V J i) ((a+·) ∘ x) =
        physicalHeatCumulant μ ht (physicalOneMarkedSlots V J i) x := by
    have hs := physicalMarkedValid_slots_translate hm (pow_pos hr 2) ht hε hB φ W strength C L q
      (fun j : Fin k => decide (j=i)) a x
    have hEq : (fun (j : Fin k) (ω : Ω × (Fin n → UnitTorusCandidate)) =>
        markedEffectiveChoice K (U.operator ω) (decide (j=i))) = physicalOneMarkedSlots V J i := by
      funext j ω
      by_cases hj : j=i
      · simp only [physicalOneMarkedSlots,if_pos hj,hj,decide_true,markedEffectiveChoice,if_true,J,comp_apply]
      · simp only [physicalOneMarkedSlots,if_neg hj,decide_eq_false hj,markedEffectiveChoice,Bool.false_eq_true,
          if_false,V,comp_apply]
    rw [← hEq]
    exact hs
  exact physicalMarkedArityProfile_eq_scaledCumulantNorm μ ht hr hM V J hV hJ hVb hJb i e hS

set_option maxHeartbeats 2900000 in
theorem exists_physicalMarkedValidArity_polylog_of_centered_point_and_rough
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength B : ℝ} {k k₀ k₁ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hc : 0 < c)
    (hStr : 0 < strength) (hB : 0 ≤ B) (hk : 0 < k) (hk₀ : 1 ≤ k₀) (hk₁ : k₀ ≤ k₁)
    (e : Fin (k+1) × Bool ≃ Fin ((2*k+1)+1)) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q+ε*φ.radius ≤ A*r →
      let μ := physicalScreeningProductLaw P L q
      let U₀ := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningOnProduct m hm U₀ q
      let Uv := physicalScreeningValidOnProduct hm U₀ q
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := effectivePotential K ∘ U.operator
      let J := effectiveMarked K ∘ U.operator
      let Vv := effectivePotential K ∘ Uv.operator
      let Jv := effectiveMarked K ∘ Uv.operator
      let z₀ := roughThreshold strength L k₀
      let z₁ := roughThreshold strength L k₁
      (∀ ω, physicalScreeningGapAt m hm hr δ (Uv.operator ω)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z₀ V x)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c*L*z₀^2)))) →
      (∀ y : UnitTorus, eLpNorm (centeredKernelStatistic μ
        (fun ω => r^4*(physicalHeatSmoothedKernel ht (J ω) (0,y)).re)) (k+1) μ ≤ ENNReal.ofReal (B*(2*z₁))) →
      physicalMarkedArityProfile μ ht Vv Jv r 8 (k+1) ≤ ENNReal.ofReal
        (C*(1+Real.log L)^((k+1)*k₁+4*(2*k+1)+8)*(strength*L^(-1/2:ℝ))^(k+1)) := by
  obtain ⟨C,L₀,hC,hL₀,hF⟩ := exists_physicalMarkedCumulantNorm_polylog_of_centered_point_and_rough
    (P := P) hm hδ hα hA hc hStr hB hk hk₀ hk₁ e
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r L hCl hε hr hL hR hπ hTime counterterm q hReach
    μ U₀ U Uv K ht V J Vv Jv z₀ z₁ hGap hTail hMarked
  have hGa : ∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω) := by
    filter_upwards [ae_validScreeningSample_eq P L q] with ω hω
    have h := hGap ω
    change physicalScreeningGapAt m hm hr δ ((physicalScreeningValidOnProduct hm U₀ q).operator ω) at h
    rwa [physicalScreeningValidOnProduct_operator,hω,id_eq] at h
  have hBnd := hF φ W hCl hε hr hL hR hπ hTime counterterm q hReach hGa hTail hMarked
  let F (i : Fin (k+1)) (ω : Ω × (Fin n → UnitTorusCandidate)) := if i=0 then J ω else V ω
  have hEq : physicalOneMarkedSlots Vv Jv (0:Fin (k+1)) = fun i => F i ∘ validScreeningSample := by
    funext i ω
    have hh := physicalScreeningValidOnProduct_operator hm U₀ q ω
    by_cases hi : i=0
    · simp only [physicalOneMarkedSlots,if_pos hi,Jv,J,F,comp_apply,Uv,U,hh]
    · simp only [physicalOneMarkedSlots,if_neg hi,Vv,V,F,comp_apply,Uv,U,hh]
  have hRel : physicalRelativeCumulant μ ht (physicalOneMarkedSlots Vv Jv (0:Fin (k+1))) e =
      physicalRelativeCumulant μ ht F e := by
    rw [hEq]
    funext x
    exact congrFun (physicalHeatCumulant_comp_validScreeningSample P L q ht F) (Fin.cons 0 x ∘ e)
  have hP : (2-2*((k+1:ℕ):ℤ)) = -(2*(k:ℤ)) := by push_cast; ring
  rw [physicalMarkedArityProfile_valid_eq_anchored hm hr ht hδ hε hCl φ W strength counterterm L q (0:Fin (k+1)) e hGap,
    hRel,hP]
  exact ENNReal.ofReal_le_ofReal hBnd

end FixedMass
