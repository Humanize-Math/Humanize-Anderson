import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-! A centered observation paired with a distant block. The independent
surrogates need not have zero mean, or even have the same laws as the
original variables. The size of their bias is estimated explicitly. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate
set_option maxHeartbeats 600000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {M K A B : ℝ} {X Y U V : Z → ℂ}

theorem independent_product (hu : Measurable U) (hv : Measurable V) (hi : IndepFun U V μ) :
    (∫ z, U z * V z ∂μ) = (∫ z, U z ∂μ) * ∫ z, V z ∂μ := by
  let f (z : ℂ × ℂ) := z.1 * z.2
  have he := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp hi
  have hm : Measurable f := measurable_fst.mul measurable_snd
  have h : (∫ z, U z * V z ∂μ) = ∫ z, f z ∂μ.map (fun x => (U x,V x)) :=
    (integral_map (hu.prodMk hv).aemeasurable hm.aestronglyMeasurable).symm
  rw [h,he]
  refine (integral_prod_mul (fun x : ℂ => x) (fun x : ℂ => x)).trans ?_
  exact congrArg₂ (· * ·) (integral_map hu.aemeasurable measurable_id.aestronglyMeasurable)
    (integral_map hv.aemeasurable measurable_id.aestronglyMeasurable)

structure CBound (X : Z → ℂ) (M : ℝ) : Prop where
  meas : Measurable X
  nonneg : 0 ≤ M
  size : ∀ z, ‖X z‖ ≤ M

namespace CBound

variable (x : CBound X M) (y : CBound Y K)

include x y in
theorem product : CBound (fun z => X z * Y z) (M*K) :=
  ⟨x.meas.mul y.meas,mul_nonneg x.nonneg y.nonneg,fun z =>
    (norm_mul _ _).le.trans (mul_le_mul (x.size z) (y.size z) (norm_nonneg _) x.nonneg)⟩

include x

theorem conjugate : CBound (fun z => conj (X z)) M :=
  ⟨continuous_star.measurable.comp x.meas,x.nonneg,fun z => by rw [Complex.norm_conj]; exact x.size z⟩

theorem integrable : Integrable X μ :=
  (integrable_const M).mono' x.meas.aestronglyMeasurable (.of_forall x.size)

theorem average : ‖∫ z, X z ∂μ‖ ≤ M :=
  (norm_integral_le_of_norm_le (integrable_const M) (.of_forall x.size)).trans_eq (by simp)

theorem diff_avg {U : Z → ℂ} (u : CBound U M) (h : ∀ z, ‖X z-U z‖ ≤ A) :
    ‖(∫ z, X z ∂μ)-(∫ z, U z ∂μ)‖ ≤ A := by
  rw [← integral_sub x.integrable u.integrable]
  exact (norm_integral_le_of_norm_le (integrable_const A) (.of_forall h)).trans_eq (by simp)

omit x in
include y in
theorem product_error {U V : Z → ℂ} (u : CBound U M)
    (h₁ : ∀ z, ‖X z-U z‖ ≤ A) (h₂ : ∀ z, ‖Y z-V z‖ ≤ B) (z : Z) :
    ‖X z*Y z-U z*V z‖ ≤ A*K + M*B := by
  rw [show X z*Y z-U z*V z = (X z-U z)*Y z + U z*(Y z-V z) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (h₁ z) (y.size z) (norm_nonneg _) ((norm_nonneg _).trans (h₁ z))
  · rw [norm_mul]
    exact mul_le_mul (u.size z) (h₂ z) (norm_nonneg _) u.nonneg

include y in
theorem centered_product (hx : (∫ z, X z ∂μ) = 0)
    (u : CBound U M) (v : CBound V K)
    (hi : IndepFun U V μ) (h₁ : ∀ z, ‖X z-U z‖ ≤ A) (h₂ : ∀ z, ‖Y z-V z‖ ≤ B) :
    ‖∫ z, X z*Y z ∂μ‖ ≤ 2*A*K + M*B := by
  have hh := (x.product y).diff_avg (μ := μ) (u.product v) (y.product_error u h₁ h₂)
  rw [independent_product u.meas v.meas hi] at hh
  have hm := x.diff_avg (μ := μ) u h₁
  rw [hx,zero_sub,norm_neg] at hm
  let T := (∫ z, U z ∂μ) * ∫ z, V z ∂μ
  have ht : ‖T‖ ≤ A*K := by
    unfold T
    rw [norm_mul]
    exact mul_le_mul hm v.average (norm_nonneg _) ((norm_nonneg _).trans hm)
  calc
    _ ≤ ‖(∫ z, X z*Y z ∂μ)-T‖ + ‖T‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((∫ z, X z*Y z ∂μ)-T) T
    _ ≤ _ := (add_le_add hh ht).trans_eq (by ring)

end CBound
end Critical.Shield.Alarm.Mass
