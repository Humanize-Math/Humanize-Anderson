import Critical.StayKernel

/-!
# Integrability of the high-kernel moment at a fixed cutoff

The numerical size of the fixed-cutoff envelope is irrelevant. It is
used only to make all row integrals and both subsequent integrals genuine
Bochner integrals before applying the uniform moment estimates.
-/
noncomputable section
namespace Critical.Stay.Source.Kernel
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {d : Modes.Sample Ω}
  {S g : ℝ} {b : Source Q d S} (h : Kernel b g) (M : ℝ)

private theorem scalar_meas (r : Ω → ℝ) (u : Ω → ℂ) (hr : Measurable r)
    (hu : Measurable u) (g : ℝ) :
    Measurable (fun p => highMoment M g (r p) (u p)) := by
  have hm : Measurable (fun _ : Ω => M) := measurable_const
  have hg : Measurable (fun _ : Ω => g) := measurable_const
  exact ((hm.mul hr.abs).mul hg).mul (hu.norm.pow_const (29:ℕ))

private theorem shift_r (r : UnitTorus → UnitTorus → ℝ) (hr : Measurable (Function.uncurry r)) :
    Measurable (fun p : (Ω × UnitTorus) × UnitTorus => r p.1.2 p.2) :=
  hr.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

private theorem shift_u (u : Ω → UnitTorus → UnitTorus → ℂ)
    (hu : Measurable (fun p : Ω × UnitTorus × UnitTorus => u p.1 p.2.1 p.2.2)) :
    Measurable (fun p : (Ω × UnitTorus) × UnitTorus => u p.1.1 p.1.2 p.2) :=
  hu.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem moment_meas : Measurable (fun p : (Ω × UnitTorus) × UnitTorus =>
    highMoment M g (h.ρ p.1.2 p.2) (h.high p.1.1 p.1.2 p.2)) :=
  scalar_meas M (fun p : (Ω × UnitTorus) × UnitTorus => h.ρ p.1.2 p.2)
    (fun p => h.high p.1.1 p.1.2 p.2)
    (shift_r h.ρ h.meas_ρ) (shift_u h.high h.meas_high) g

theorem moment_bound (x : Ω) (z y : UnitTorus) :
    ‖highMoment M g (h.ρ z y) (h.high x z y)‖ ≤ |M| * h.B * |g| * h.B^29 := by
  simp only [highMoment,Real.norm_eq_abs,abs_mul,abs_abs,abs_pow,
    abs_of_nonneg (norm_nonneg _)]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _)
      ((h.high_le x z y).trans (h.u_bounded x z y)) 29) (by positivity) ?_
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.rho_bounded z y) (abs_nonneg _)) (abs_nonneg _)
  · exact mul_nonneg (mul_nonneg (abs_nonneg _) h.nonneg) (abs_nonneg _)

theorem row (x : Ω) (z : UnitTorus) :
    Integrable (fun y => highMoment M g (h.ρ z y) (h.high x z y)) := by
  have hs : Measurable (fun y : UnitTorus => ((x,z),y)) :=
    measurable_const.prodMk measurable_id
  have hm : Measurable (fun y => highMoment M g (h.ρ z y) (h.high x z y)) :=
    (h.moment_meas M).comp hs
  exact (integrable_const _).mono' hm.aestronglyMeasurable
    (.of_forall fun y => h.moment_bound M x z y)

theorem rows_meas : Measurable (fun p : Ω × UnitTorus => highRows M g h.ρ (h.high p.1) p.2) :=
  (h.moment_meas M).stronglyMeasurable.integral_prod_right'.measurable

private def limit : ℝ := ∫ _y : UnitTorus, |M| * h.B * |g| * h.B^29

private theorem rows_bound (x : Ω) (z : UnitTorus) :
    ‖(highRows M g h.ρ (h.high x) z)^2‖ ≤ (h.limit M)^2 := by
  have hb : ‖highRows M g h.ρ (h.high x) z‖ ≤ h.limit M :=
    norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun y => h.moment_bound M x z y)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

theorem rows_int (x : Ω) : Integrable (fun z => (highRows M g h.ρ (h.high x) z)^2) := by
  have hm : Measurable (fun z => highRows M g h.ρ (h.high x) z) :=
    (h.rows_meas M).comp (measurable_const.prodMk measurable_id)
  exact (integrable_const _).mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun z => h.rows_bound M x z)

theorem mass_meas : Measurable (fun x => highMass M g h.ρ (h.high x)) :=
  ((h.rows_meas M).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem mass : Integrable (fun x => highMass M g h.ρ (h.high x)) (Q : Measure Ω) := by
  refine (integrable_const (∫ _z : UnitTorus, (h.limit M)^2)).mono'
    (h.mass_meas M).aestronglyMeasurable ?_
  filter_upwards with x
  exact norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun z => h.rows_bound M x z)

end Critical.Stay.Source.Kernel
