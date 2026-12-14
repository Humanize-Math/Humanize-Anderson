import FixedMass.PhysicalRoughGapMoments
import FixedMass.RoughEnvelopeMoments

/-! Uniform moment bounds for the screened rough envelope, v9, §3.2. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem exists_screenedRoughKernelSupremum_all_moments
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L r z₀ : ℝ}, 0 < L →
      0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let V := fun ω ↦ effectivePotential K (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → P (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (A * Real.exp (-(c * L * z ^ 2)))) →
      ∀ (x : UnitTorus) (p : ℕ), 0 < p →
      eLpNorm (fun ω ↦ physicalRoughKernelSupremum ht r (V ω) x) p P ≤
        ENNReal.ofReal (z₀ + C * Real.sqrt p / Real.sqrt L) := by
  obtain ⟨D₀,_,hUniform⟩ := exists_physicalRoughKernelEnvelope_le_of_gap hm hδ hα
  let D := max D₀ z₁
  have hD : 0 < D := hz₁.trans_le (le_max_right _ _)
  let a := c * (z₁/D)^2
  have ha : 0 < a := mul_pos hc (sq_pos_of_pos (div_pos hz₁ hD))
  let C := (1 + A*Real.exp 1) * (Real.sqrt a)⁻¹
  have hC : 0 < C := by
    have hA₀ := zero_lt_one.trans_le hA
    dsimp only [C]
    positivity
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ L r z₀ hL hz₀ hz₀₁ hr hr₁ hπ hTime U hGap ht K V hTail x p hp
  let X (ω : Ω) := physicalRoughKernelSupremum ht r (V ω) x
  have hV : ∀ f, Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
      U.operator_measurable m (r ^ 2) hm (pow_pos hr 2)
  have hX : Measurable X := measurable_physicalRoughKernelSupremum ht hr V hV x
  have hX₀ (ω : Ω) : 0 ≤ X ω := physicalRoughKernelSupremum_nonneg ht hr (V ω) x
  have hBound : ∀ᵐ ω ∂P, X ω ≤ D := hGap.mono fun ω hω ↦
    ((physicalRoughKernelSupremum_le_iff ht hr (V ω) x).2 fun a _ b ↦ hUniform hr hr₁ hπ hTime U ω hω a b).trans
      (le_max_left _ _)
  have hBounded (z : ℝ) (hz : z ∈ Icc z₀ z₁) : P {ω | z < X ω} ≤ ENNReal.ofReal (A*Real.exp (-(c*L*z^2))) := by
    have hEq : {ω | z < X ω} = (physicalRoughKernelGood ht r z V x)ᶜ := by
      ext ω
      change (z < X ω) ↔ ¬ ω ∈ physicalRoughKernelGood ht r z V x
      exact not_le.symm.trans (not_congr (physicalRoughKernelSupremum_le_iff ht hr (V ω) x))
    rw [hEq]
    exact hTail x z hz
  have hTail' (z : ℝ) (hz : z₀ ≤ z) : P {ω | z < X ω} ≤ ENNReal.ofReal (A*Real.exp (-(a*L*z^2))) := by
    have h := gaussian_tail_of_bounded_window P hD hz₀ hz₀₁ (le_max_right _ _) (mul_nonneg hc.le hL.le)
      hBound hBounded (zero_le_one.trans hA) z hz
    rwa [show c*L*(z₁/D)^2*z^2 = a*L*z^2 by dsimp only [a]; ring] at h
  refine (eLpNorm_le_of_shifted_gaussian_tail P hX hX₀ hz₀ (mul_pos ha hL) hA hTail' hp).trans_eq ?_
  congr 1
  rw [Real.sqrt_mul ha.le, mul_inv]
  dsimp only [C]
  ring

end FixedMass
