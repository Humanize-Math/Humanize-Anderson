import Critical.StayProduct

/-!
# Spatial kernel data for the first-contact product estimate

The envelope ρ includes the spatial scaling. Its row and column masses
are at most one. B is only a bound at a fixed cutoff and does not enter
the Schur estimate or the high-moment budget.
-/
noncomputable section
namespace Critical.Stay.Source
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω} {d : Modes.Sample Ω}
  {S g : ℝ} {b : Source Q d S}

structure Kernel (b : Source Q d S) (g : ℝ) where
  ρ : UnitTorus → UnitTorus → ℝ
  u : Ω → UnitTorus → UnitTorus → ℂ
  meas_ρ : Measurable (Function.uncurry ρ)
  meas_u : Measurable (fun p : Ω × UnitTorus × UnitTorus => u p.1 p.2.1 p.2.2)
  B : ℝ
  nonneg : 0 ≤ B
  rho_bounded : ∀ z y, |ρ z y| ≤ B
  u_bounded : ∀ x z y, ‖u x z y‖ ≤ B
  rows : ∀ z, (∫ y, |ρ z y|) ≤ 1
  cols : ∀ y, (∫ z, |ρ z y|) ≤ 1
  kernel : ∀ x (f : UnitTorusL2), ∀ᵐ z ∂(volume : Measure UnitTorus),
    (b.W x f) z = ∫ y, (ρ z y : ℂ) * (g : ℂ) * u x z y * f y

namespace Kernel
variable (h : Kernel b g)

def high (x : Ω) (z y : UnitTorus) :=
  if g^(3/4:ℝ) ≤ g*‖h.u x z y‖ then h.u x z y else 0

theorem high_le (x : Ω) (z y : UnitTorus) : ‖h.high x z y‖ ≤ ‖h.u x z y‖ := by
  unfold high
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem threshold (x : Ω) (z y : UnitTorus) :
    h.high x z y = 0 ∨ g^(3/4:ℝ) ≤ g*‖h.high x z y‖ := by
  unfold high
  split
  · exact Or.inr ‹_›
  · exact Or.inl rfl

theorem meas_high :
    Measurable (fun p : Ω × UnitTorus × UnitTorus => h.high p.1 p.2.1 p.2.2) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_const.mul h.meas_u.norm))
    h.meas_u measurable_const

def full (x : Ω) (p : UnitTorus × UnitTorus) :=
  (h.ρ p.1 p.2 : ℂ) * (g : ℂ) * h.u x p.1 p.2

theorem full_meas (x : Ω) : Measurable (h.full x) :=
  ((Complex.continuous_ofReal.measurable.comp h.meas_ρ).mul measurable_const).mul
    (h.meas_u.comp (measurable_const.prodMk measurable_id))

theorem full_bound (x : Ω) (p : UnitTorus × UnitTorus) :
    ‖h.full x p‖ ≤ h.B * |g| * h.B := by
  simp only [full,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h.rho_bounded _ _) (abs_nonneg _))
    (h.u_bounded _ _ _) (norm_nonneg _) (mul_nonneg h.nonneg (abs_nonneg _))

theorem full_row (x : Ω) (z : UnitTorus) : Integrable (fun y => ‖h.full x (z,y)‖) := by
  refine (integrable_const (h.B * |g| * h.B)).mono'
    (((h.full_meas x).comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact h.full_bound x (z,y)

/-- A deterministic row estimate transfers an essential supremum bound
through the full centered potential for each fixed realization. -/
theorem infinity (x : Ω) (f : UnitTorusL2) {C M : ℝ} (hm : 0 ≤ M)
    (hc : ∀ z, (∫ y, ‖(h.ρ z y:ℂ) * (g:ℂ) * h.u x z y‖) ≤ C)
    (hf : ∀ᵐ y ∂(volume : Measure UnitTorus), ‖f y‖ ≤ M) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), ‖b.W x f z‖ ≤ C*M := by
  filter_upwards [h.kernel x f] with z hz
  rw [hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc z) hm)
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.full_row x z).mul_const M) ?_
  filter_upwards [hf] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

end Kernel
end Critical.Stay.Source
