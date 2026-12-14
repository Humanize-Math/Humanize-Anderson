import FixedMass.RareRayleighScales
import FixedMass.ScreeningPhysicalGap

/-! Later screening stages add nonnegative multipliers to the
screened form, including every stage strictly before the tested radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

theorem physicalScreeningPath_append {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (before after : List (ScreeningStep Ω)) :
    physicalScreeningPath m hm U (before ++ after) =
      physicalScreeningPath m hm (physicalScreeningPath m hm U before) after := by
  induction before generalizing U with
  | nil => rfl
  | cons s before ih =>
    exact ih (U.advance m hm s.radius s.candidates s.measurable_candidates)

theorem physicalScreeningPath_operator_sub_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (m : ℝ) (hm : 0 < m) (U : ScreeningPotentialSection Ω)
    (steps : List (ScreeningStep Ω)) (ω : Ω) (f : UnitTorusL2) :
    0 ≤ (⟪f,(U.operator ω-(physicalScreeningPath m hm U steps).operator ω) f⟫_ℂ).re := by
  induction steps generalizing U with
  | nil => simp [physicalScreeningPath]
  | cons s ss ih =>
    let V := U.advance m hm s.radius s.candidates s.measurable_candidates
    let D := U.incrementSection m hm s.radius s.candidates s.measurable_candidates
    let W := physicalScreeningPath m hm V ss
    have hD : 0 ≤ (⟪f,D.operator ω f⟫_ℂ).re :=
      D.operator_inner_nonneg ω f
        (U.incrementSection_value_nonneg m hm s.radius s.candidates s.measurable_candidates ω)
    have hW : 0 ≤ (⟪f,(V.operator ω-W.operator ω) f⟫_ℂ).re := ih V
    have hV : V.operator ω = U.operator ω-D.operator ω :=
      U.advance_operator m hm s.radius s.candidates s.measurable_candidates ω
    have hEq : U.operator ω-W.operator ω = D.operator ω+(V.operator ω-W.operator ω) := by
      rw [hV]
      abel
    change 0 ≤ (⟪f,(U.operator ω-W.operator ω) f⟫_ℂ).re
    rw [hEq,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    exact add_nonneg hD hW

namespace RareRayleighScales

/-- The small Rayleigh test at the actual pre-modification endpoint
supplies the finite energy bound at every earlier screened radius. -/
theorem highZoom_energy_of_screening_prefix (d : RareRayleighScales)
    {Ω : Type*} [MeasurableSpace Ω] {m δ : ℝ} (hm : 0 < m)
    (init : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
    (earlier : ℕ → ℕ → List (ScreeningStep Ω)) (final : ℕ → List (ScreeningStep Ω))
    (hPrefix : ∀ j, ∀ᶠ n in atTop, ∃ ss, final n = earlier j n ++ ss)
    (p : ℕ → UnitTorusH1Ambient)
    (hSmall : ∀ n, d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n)
      ((physicalScreeningPath m hm (init n) (final n)).operator (ω n)) (p n) ≤ 6*δ) :
    let U (j n : ℕ) := (physicalScreeningPath m hm (init n) (earlier j n)).operator (ω n)
    let B (j n : ℕ) := U j n-(physicalScreeningPath m hm (init n) (final n)).operator (ω n)
    ∀ j, ∀ᶠ n in atTop, (∀ x, 0 ≤ (⟪x,B j n x⟫_ℂ).re) ∧
      d.baseline n*graphScreenedEnergy m (d.baseline n) hm (d.baseline_pos n)
        (U j n-B j n) (p n) ≤ 6*δ := by
  intro U B j
  filter_upwards [hPrefix j] with n hn
  obtain ⟨ss,hss⟩ := hn
  constructor
  · intro f
    dsimp only [B,U]
    rw [hss,physicalScreeningPath_append]
    exact physicalScreeningPath_operator_sub_nonneg m hm
      (physicalScreeningPath m hm (init n) (earlier j n)) ss (ω n) f
  · exact (show U j n-B j n = (physicalScreeningPath m hm (init n) (final n)).operator (ω n) by
      dsimp only [B]
      abel) ▸ hSmall n

end RareRayleighScales
end FixedMass
