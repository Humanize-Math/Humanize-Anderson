import FixedMass.PhysicalOrdinaryMarkedCrude
import FixedMass.PhysicalAnchoredTransport
import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.PhysicalArityProfile

/-! The rough-tail bound for actual ordinary screened cumulants in
the normalized endpoint profile used by the schedule Duhamel estimate. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalArityProfile_polylog_of_rough {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength : ℝ} {k k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) (hk : 0 < k)
    (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε*φ.radius ≤ A*r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let z := roughThreshold strength L k₀
      (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2)))) →
      physicalArityProfile μ ht V r 8 k ≤
        ENNReal.ofReal (C * (1+Real.log L)^(k*k₀+4*(2*k-1)+8) *
          (strength*L^(-1/2 : ℝ))^k) := by
  obtain ⟨C,L₀,hC,hL₀,h⟩ := exists_physicalOrdinaryCumulantNorm_polylog_of_rough
    (P := P) hm hδ hα hA hc hstrength hk₀ hk e
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r L hBclamp hε hr hL hr₁ hπ hTime counterterm q hReach μ U K ht V z hGap hTail
  let c₀ := δ/r^2
  have hc₀ : 0 < c₀ := div_pos hδ (sq_pos_of_pos hr)
  let M := U.bound+U.bound^2*c₀⁻¹
  have hM : 0 ≤ M := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hVB (ω : Ω × (Fin n → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    have hh := (effective_fields_norm_le hm (sq_pos_of_pos hr) hc₀ _ (U.operator_inner_symmetric ω) (hGap ω)).1
    exact hh.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (inv_nonneg.mpr hc₀.le)))
  have hS (x : UnitTorus) (y : Fin k × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : Fin k ↦ V) (fun j ↦ x+y j) =
        physicalHeatCumulant μ ht (fun _ : Fin k ↦ V) y :=
    physicalEffectiveCumulant_translate ht φ W m (r^2) hm (pow_pos hr 2) hBclamp hε
      strength counterterm L q (fun _ : Fin k ↦ false) y x
  have hI := integrable_weighted_physicalRelativeCumulant_of_operator_bound μ ht hr hM
    (fun _ : Fin k ↦ V) (fun _ ↦ hV) (fun _ ↦ hVB) e
  unfold physicalArityProfile
  rw [physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ ht hr k (fun _ ↦ V) e
    (fun _ ↦ hV) hS hI]
  exact ENNReal.ofReal_le_ofReal (h φ W hBclamp hε hr hL hr₁ hπ hTime counterterm q hReach
    (.of_forall hGap) hTail)

end FixedMass

