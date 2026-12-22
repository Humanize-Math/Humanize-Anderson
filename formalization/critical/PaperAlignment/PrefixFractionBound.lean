import PaperAlignment.PrefixWidth

/-! A common Gaussian estimate for the smoothing time and for the part of the eighth-time kernel left in the connector. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall OffBall.Source Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance thinGaussianFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance thinGaussianProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

structure FractionBound (δ x κ A : ℝ) : Prop where
  large : 1 ≤ A
  bound : ∀ p y : UnitTorus, ‖torusHeatKernel 1 (δ * radiusTime x) (p,y)‖ ≤
    A/(Real.exp x)^4 * Real.exp (-(9*κ)*(dist p y/Real.exp x))

theorem fraction_bound {δ : ℝ} (hd : 0 < δ) (hu' : δ ≤ 1/8) (κ : ℝ) : ∃ A, ∀ {x : ℝ}, Real.exp x ≤ 1 → FractionBound δ x κ A := by
  obtain ⟨B,hB,hb⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨1+δ⁻¹^2*B*Real.exp ((9*κ)^2),?_⟩
  intro x hx
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  have ht : δ*w^2 ≤ 1 := by
    have hu := pow_le_one₀ hw.le hx (n := 2)
    linarith only [mul_le_mul_of_nonneg_left hu hd.le,hu']
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  intro p y
  rw [torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 1 (δ*radiusTime x) (p-y) from
    periodHeat4Real_nonneg _ _ _)]
  refine (hb (mul_pos hd (pos x)) ht (p-y)).trans ?_
  rw [dist_zero_right,← dist_eq_norm]
  have he : Real.exp (-(dist p y^2) / (8*(δ*w^2))) ≤
      Real.exp ((9*κ)^2)*Real.exp (-(9*κ)*(dist p y/w)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have hu : -(dist p y^2) / (8*(δ*w^2)) ≤ -(dist p y/w)^2 := by
      rw [neg_div,div_pow]
      apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith only [mul_le_mul_of_nonneg_right hu' (sq_nonneg w)])
    linarith only [hu,sq_nonneg (9*κ-dist p y/w),sq_nonneg (9*κ),sq_nonneg (dist p y/w)]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ B * (δ*w^2)⁻¹ ^ 2)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (Real.exp_pos _).le))
  change B * (δ*w^2)⁻¹ ^ 2 * _ =
    δ⁻¹^2*B*Real.exp ((9*κ)^2)/w^4 * _
  field_simp
  ring


end Critical.Shield.Alarm.Mass.Force
