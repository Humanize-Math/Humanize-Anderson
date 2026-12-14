import FixedMass.PhysicalArityProfileCrude
import FixedMass.PhysicalArityProfileValidMarks
import FixedMass.PhysicalCumulantClock

/-! Crude arity estimates on valid samples, from the rough tail of the
original physical product law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileValidCrudeUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_physicalArityProfile_valid_clock_polylog_of_rough {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m δ α A c strength : ℝ} {k k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A) (hc : 0 < c)
    (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) (hk : 0 < k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r₀ L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀) (s : ℝ),
      L₀ ≤ L → ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      let r := Real.exp s*r₀
      let hr := mul_pos (Real.exp_pos s) hr₀
      let μ := physicalScreeningProductLaw P L q
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let Uv := physicalScreeningValidOnProduct hm U q
      let V := ordinaryEffectivePath hm r₀ Uv.operator s
      let Vr := ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm U q).operator s
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      (∀ p, physicalScreeningGapAt m hm hr δ (Uv.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood hT r z Vr x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2)))) →
      physicalArityProfile μ ht V r 8 k ≤
        ENNReal.ofReal (C * (1+Real.log L)^(k*k₀+4*(2*k-1)+8) *
          (strength*L^(-1/2 : ℝ))^k) := by
  obtain ⟨C,L₀,hC,hL₀,hCrude⟩ := exists_physicalOrdinaryCumulantNorm_polylog_of_rough
    (P := P) hm hδ hα hA hc hstrength hk₀ hk e
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r₀ L hBclamp hε hr₀ s hL counterterm q r hr μ U Uv V Vr ht hT z
    hR hπ hTime hReach hGap hTail
  let R := physicalScreeningOnProduct m hm U q
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let d := δ/r^2
  have hd : 0 < d := div_pos hδ (sq_pos_of_pos hr)
  let M := Uv.bound+Uv.bound^2*d⁻¹
  have hM : 0 ≤ M := add_nonneg Uv.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hd.le))
  have hτ : cutoffTime r₀ s = r^2 := cutoffTime_eq_clockRadius_sq r₀ s
  have hK : cutoffGreenLog m hm r₀ s = K := by
    change cutoffGreenPath m hm (cutoffTime r₀ s) = K
    rw [hτ,cutoffGreenPath_of_pos hm (pow_pos hr 2)]
  have hV : V = fun p ↦ effectivePotential K (Uv.operator p) := by
    change (fun p ↦ effectivePotential (cutoffGreenLog m hm r₀ s) (Uv.operator p)) = _
    rw [hK]
  have hVr : Vr = fun p ↦ effectivePotential K (R.operator p) := by
    change (fun p ↦ effectivePotential (cutoffGreenLog m hm r₀ s) (R.operator p)) = _
    rw [hK]
  have hRaw : ∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (R.operator p) := by
    filter_upwards [ae_validScreeningSample_eq P L q] with p hp
    have h := hGap p
    rwa [physicalScreeningValidOnProduct_operator,hp,id_eq] at h
  have hApply (f : UnitTorusL2) : Measurable (fun p ↦ V p f) := by
    rw [hV]
    exact measurable_effectivePotential_total_apply Uv.operator Uv.bound_nonneg
      Uv.operator_norm_le Uv.operator_measurable m (r^2) hm (pow_pos hr 2) f
  have hBound (p : Ω × (Fin n → UnitTorusCandidate)) : ‖V p‖ ≤ M := by
    rw [hV]
    exact ((effective_fields_norm_le hm (pow_pos hr 2) hd _ (Uv.operator_inner_symmetric p) (hGap p)).1).trans
      (add_le_add (Uv.operator_norm_le p) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (Uv.operator_norm_le p) 2) (inv_nonneg.mpr hd.le)))
  have hAE := physicalHeatCumulant_validEffectivePath (I := Fin k) P L q (r₀ := r₀) hm hT U s
  have hSta (x : UnitTorus) (y : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ hT (fun _ : Fin k ↦ V) (fun j ↦ x+y j) =
        physicalHeatCumulant μ hT (fun _ : Fin k ↦ V) y := by
    change physicalHeatCumulant μ hT (fun _ : Fin k ↦ V) (fun j ↦ x+y j) = _
    rw [show physicalHeatCumulant μ hT (fun _ : Fin k ↦ V) = physicalHeatCumulant μ hT
      (fun _ : Fin k ↦ Vr) from hAE,hVr]
    exact physicalEffectiveCumulant_translate hT φ W m (r^2) hm (pow_pos hr 2)
      hBclamp hε strength counterterm L q (fun _ : Fin k ↦ false) y x
  have hI := integrable_weighted_physicalRelativeCumulant_of_operator_bound μ hT hr hM
    (fun _ : Fin k ↦ V) (fun _ ↦ hApply) (fun _ ↦ hBound) e
  have hTail' := hTail
  rw [hVr] at hTail'
  have hQ := hCrude φ W hBclamp hε hr hL hR hπ hTime counterterm q hReach hRaw hTail'
  unfold physicalArityProfile
  rw [physicalHeatCumulant_eq_of_time_eq μ ht hT (congrArg (α*·) hτ),
    physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ hT hr k (fun _ ↦ V) e
      (fun _ ↦ hApply) hSta hI,
    show physicalRelativeCumulant μ hT (fun _ : Fin k ↦ V) e =
      physicalRelativeCumulant μ hT (fun _ : Fin k ↦ Vr) e from
      physicalRelativeCumulant_validEffectivePath P L q hm hT U s e,hVr]
  exact ENNReal.ofReal_le_ofReal hQ

end FixedMass
