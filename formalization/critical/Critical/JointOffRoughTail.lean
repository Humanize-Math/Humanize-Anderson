import Critical.JointOffRough

/-! A bounded comparison window suffices for all moments of the two
truncated endpoints. No isotropic formula for the screened inverse is
used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 630000

variable {b c a t w z₀ z₁ A D H L : ℝ} {M : Test} {x y : UnitTorus}
  {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

def RoughWindow (μ : Measure Z) (V : Z → UnitTorusOperator) (ht : 0 < t)
    (w L z₀ z₁ a A : ℝ) :=
  ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
    μ (physicalRoughKernelGood ht w z V x)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(a*L*z^2)))

theorem window (hD : 0 ≤ D) (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {t w L z₀ : ℝ} {V : Z → UnitTorusOperator} (ht : 0 < t), 0 < w → 0 < L →
      0 ≤ z₀ → z₀ ≤ z₁ → (∀ f, Measurable (fun z => V z f)) →
      RoughWindow μ V ht w L z₀ z₁ a A → ∀ x, ∀ n : ℕ, 0 < n →
        let Y (z) := row ht w D (V z) x
        Integrable (fun z => Y z ^ n) μ ∧
        (∫ z, Y z ^ n ∂μ) ≤ (z₀ + C*Real.sqrt n/Real.sqrt L)^n := by
  let B := max D z₁
  have hB : 0 < B := hz₁.trans_le (le_max_right _ _)
  let α := a*(z₁/B)^2
  have hα : 0 < α := by unfold α; positivity
  have hA' := zero_lt_one.trans_le hA
  let C := (1+A*Real.exp 1)*(Real.sqrt α)⁻¹
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro Z _ μ _ t w L z₀ V ht hw hl hz hzz hv h x n hn Y
  have hm : Measurable Y :=
    measurable_const.min (measurable_physicalRoughKernelSupremum ht hw V hv x)
  have hy (u) : 0 ≤ Y u := row_nonneg ht hw hD (V u) x
  have hbound : ∀ᵐ u ∂μ, Y u ≤ B := .of_forall fun _ =>
    (min_le_left _ _).trans (le_max_left _ _)
  have hi : Integrable (fun u => Y u ^ n) μ := by
    refine (integrable_const (B^n)).mono' (hm.pow_const n).aestronglyMeasurable ?_
    filter_upwards [hbound] with u hu
    rw [Real.norm_of_nonneg (pow_nonneg (hy _) _)]
    exact pow_le_pow_left₀ (hy u) hu _
  have win (q : ℝ) (hq : q ∈ Icc z₀ z₁) :
      μ {u | q < Y u} ≤ ENNReal.ofReal (A*Real.exp (-(a*L*q^2))) := by
    refine (measure_mono ?_).trans (h x q hq)
    intro u hu hu'
    have hrough : physicalRoughKernelSupremum ht w (V u) x ≤ q :=
      (physicalRoughKernelSupremum_le_iff ht hw (V u) x).mpr hu'
    exact (not_le_of_gt (show q < Y u from hu)) ((min_le_right _ _).trans hrough)
  have all (q : ℝ) (hq : z₀ ≤ q) :
      μ {u | q < Y u} ≤ ENNReal.ofReal (A*Real.exp (-(α*L*q^2))) := by
    have hh := gaussian_tail_of_bounded_window μ hB hz hzz (le_max_right _ _)
      (mul_nonneg ha.le hl.le) hbound win hA'.le q hq
    rwa [show a*L*(z₁/B)^2*q^2 = α*L*q^2 by unfold α; ring] at hh
  refine ⟨hi,(eLpNorm_nonneg_nat_le_iff μ hy (by positivity) hn hi).mp ?_⟩
  refine (eLpNorm_le_of_shifted_gaussian_tail μ hm hy hz (mul_pos hα hl) hA all hn).trans_eq ?_
  congr 1
  rw [Real.sqrt_mul hα.le,mul_inv]
  unfold C
  ring

end Critical.Shield.Alarm.OffBall.Source
