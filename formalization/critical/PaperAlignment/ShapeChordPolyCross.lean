import Critical.OriginTouchReceipt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A bilinear error estimate in the real Hilbert space underlying ℂ. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Residual.Touch
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 420000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open Born Shield.Alarm ProbabilityTheory
open Critical.Shield.Method.Vary.Gauge.Shot

open Tangent.Origin Trajectory
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {X U : Ω → ℝ} {Y D : Ω → ℂ} {A B C E s : ℝ}
local notation "ν₀" => (P : Measure Ω)

theorem real_square (h : SquareBound (ν₀) X A) :
    SquareBound (ν₀) (fun z => (X z:ℂ)) A := by
  refine ⟨h.pos,?_,?_⟩
  · simpa only [Complex.norm_real] using h.int
  · simpa only [Complex.norm_real] using h.bound

theorem inner_compare
    (hx : SquareBound (ν₀) X A)
    (hy : SquareBound (ν₀) (fun z => (X z:ℂ)-Y z) B)
    (hd : SquareBound (ν₀) D C)
    (hu : SquareBound (ν₀) (fun z => D z-(U z:ℂ)) E)
    (hi : Integrable (fun z => X z*U z) (ν₀))
    (hY : Integrable Y (ν₀)) (hD : Integrable D (ν₀)) :
    |2*(∫ z, X z*U z ∂ν₀)-2*(∫ z, ⟪Y z,D z⟫_ℝ ∂ν₀)| ≤ 2*(B*C+A*E) := by
  have he (z) :
      ‖X z*U z-⟪Y z,D z⟫_ℝ‖ ≤ ‖(X z:ℂ)-Y z‖ * ‖D z‖ + ‖X z‖ * ‖D z-(U z:ℂ)‖ := by
    have hh : ⟪(X z:ℂ),(U z:ℂ)⟫_ℝ = X z*U z := by
      have hu' (r : ℝ) : (r:ℂ) = r • (1:ℂ) := by simp [Complex.real_smul]
      rw [hu' (X z),hu' (U z),real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
      simp
    rw [← hh,show ⟪(X z:ℂ),(U z:ℂ)⟫_ℝ-⟪Y z,D z⟫_ℝ =
      ⟪(X z:ℂ)-Y z,D z⟫_ℝ-⟪(X z:ℂ),D z-(U z:ℂ)⟫_ℝ by
        rw [inner_sub_left,inner_sub_right]; ring]
    refine (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ?_)
    simpa only [Complex.norm_real] using norm_inner_le_norm (𝕜:=ℝ) (X z:ℂ) (D z-(U z:ℂ))
  obtain ⟨hi₁,hb₁⟩ := hy.cross hd
  obtain ⟨hi₂,hb₂⟩ := hx.cross hu
  have h₀ : Integrable (fun z => X z*U z-⟪Y z,D z⟫_ℝ) (ν₀) :=
    (hi₁.add hi₂).mono' (hi.aestronglyMeasurable.sub
      (hY.aestronglyMeasurable.inner hD.aestronglyMeasurable)) (.of_forall he)
  have h₁ : Integrable (fun z => ⟪Y z,D z⟫_ℝ) (ν₀) := by
    refine (hi.sub h₀).congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply,sub_sub_cancel]
  rw [← mul_sub,← integral_sub hi h₁,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono h₀.norm (hi₁.add hi₂) he).trans ?_)
  simp only [Pi.add_apply,integral_add hi₁ hi₂]
  exact add_le_add hb₁ hb₂

theorem mean_compare (hr : Receipt P s E (fun z => D z-(U z:ℂ)))
    (hi : Integrable D (ν₀)) (hu : Integrable U (ν₀))
    (hs : 0 ≤ s) (hm : ∫ z, U z ∂ν₀ = 0) :
    |s*(∫ z, D z ∂ν₀).re| ≤ E ∧
      SquareBound (ν₀) (fun z => centeredRead P D z-(U z:ℂ)) E := by
  have he : (∫ z, D z-(U z:ℂ) ∂ν₀) = ∫ z, D z ∂ν₀ := by
    have hu' : Integrable (fun z => (U z:ℂ)) ν₀ := hu.ofReal
    rw [integral_sub hi hu',integral_complex_ofReal,hm,Complex.ofReal_zero,sub_zero]
  constructor
  · rw [abs_mul,abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hs).trans ?_
    have hb := norm_integral_le_integral_norm (fun z => D z-(U z:ℂ)) (μ := (ν₀))
    rw [he] at hb
    exact (mul_le_mul_of_nonneg_left hb hs).trans hr.first
  · have hh : centeredRead P (fun z => D z-(U z:ℂ)) =
        fun z => centeredRead P D z-(U z:ℂ) := by
      funext z
      rw [centeredRead,he,centeredRead]
      abel
    rw [← hh]
    exact hr.centered

end Critical.Trajectory.FirstContact.Outer.Residual.Touch
end