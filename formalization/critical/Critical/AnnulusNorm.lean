import Critical.AnnulusMeas
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace Critical.Tangent
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option maxHeartbeats 210000

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ρ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {Y B : α → ℝ} {G : α × X → ℝ}
local notation "γ" => μ.prod ρ

open scoped InnerProductSpace
open TopologicalSpace

namespace Turn
variable (r : Turn μ ρ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] Lp ℝ 2 (ρ.prod arc)) (D : α → H →L[ℝ] ℝ)

theorem mass : arc.real univ = stop := by
  rw [Measure.real,arc,Measure.restrict_apply_univ,Real.volume_Ioc,
    sub_zero,ENNReal.toReal_ofReal stop_nonneg]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem norm_sq {a : α} (hy : MemLp (r.pull Y a) 2 (ρ.prod arc)) :
    ‖r.vector Y a‖^2 = ∫ p, r.pull Y a p ^ 2 ∂ρ.prod arc := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,vector,dif_pos hy]
  apply integral_congr_ae
  filter_upwards [hy.coeFn_toLp] with p hp
  simp [hp,pow_two]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] in
theorem point {a : α} (hy : MemLp (r.pull Y a) 2 (ρ.prod arc)) :
    ‖r.primitive J Y a‖^2 ≤ ‖J‖^2 * ∫ p, r.pull Y a p ^ 2 ∂ρ.prod arc := by
  rw [← r.norm_sq hy,primitive,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((J.adjoint.le_opNorm _).trans_eq
    (by rw [ContinuousLinearMap.adjoint,LinearIsometryEquiv.norm_map])) 2

theorem pull_integral (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    (∫ a, ∫ p, r.pull Y a p ^ 2 ∂ρ.prod arc ∂μ) = stop * ∫ a, Y a ^ 2 ∂μ := by
  let f (z : α × X × ℝ) := r.pull Y z.1 z.2 ^ 2
  have hi : Integrable f (μ.prod (ρ.prod arc)) := r.pull_square hY hy
  rw [← integral_prod _ hi,← (measurePreserving_prodAssoc μ ρ arc).integral_comp' f]
  have hi' := (measurePreserving_prodAssoc μ ρ arc).integrable_comp hi.aestronglyMeasurable |>.mpr hi
  refine (integral_prod_symm _ hi').trans ?_
  have he (t : ℝ) : (∫ p, f (MeasurableEquiv.prodAssoc (p,t)) ∂γ) = ∫ a, Y a ^ 2 ∂μ := by
    refine (r.keep (-t) (F:=fun p => Y p.1 ^ 2) ((hY.comp measurable_fst).pow_const 2)).trans ?_
    simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using
      (integral_fun_fst (μ:=μ) (ν:=ρ) (fun a => Y a ^ 2))
  refine (integral_congr_ae (.of_forall he)).trans ?_
  rw [integral_const,mass,smul_eq_mul]

theorem second [SeparableSpace (Lp ℝ 2 (ρ.prod arc))] (hJ : ‖J‖^2 ≤ stop)
    (hY : Measurable Y) (hy : Integrable (fun p => Y p ^ 2) μ) :
    Integrable (fun a => ‖r.primitive J Y a‖^2) μ ∧
      (∫ a, ‖r.primitive J Y a‖^2 ∂μ) ≤ stop^2 * ∫ a, Y a ^ 2 ∂μ := by
  have hd := (r.pull_square hY hy).integral_prod_left.const_mul (‖J‖^2)
  have he : ∀ᵐ a ∂μ, ‖r.primitive J Y a‖^2 ≤ ‖J‖^2 * ∫ p, r.pull Y a p ^ 2 ∂ρ.prod arc :=
    (r.section_mem hY hy).mono fun _ ha => r.point J ha
  have hi : Integrable (fun a => ‖r.primitive J Y a‖^2) μ :=
    hd.mono' ((r.measurable_primitive J hY hy).norm.pow 2)
      (he.mono fun _ ha => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact ha)
  refine ⟨hi,(integral_mono_ae hi hd he).trans ?_⟩
  rw [integral_const_mul,r.pull_integral hY hy,← mul_assoc,pow_two stop]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ stop_nonneg)
    (integral_nonneg fun _ => sq_nonneg _)

end Turn
end Critical.Tangent
