import Critical.AnnulusNorm
import PAM4D.NoiseLinear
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
open TopologicalSpace PAM4D

namespace Turn
variable (r : Turn μ ρ)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H →L[ℝ] Lp ℝ 2 (ρ.prod arc)) (D : α → H →L[ℝ] ℝ)

section
variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
  (W : WhiteNoiseLaw ν ρ)
local notation "L₀" => Lp ℝ 2 ν

omit [IsProbabilityMeasure ρ] in
theorem copy_mem (f : L₀) :
    MemLp (fun p => W.evaluate f p.1) 2 (ρ.prod arc) := by
  apply (memLp_two_iff_integrable_sq
    ((W.measurable_evaluate f).comp measurable_fst).aestronglyMeasurable).mpr
  have hi : Integrable (fun x => W.evaluate f x ^ 2) ρ := by
    simpa only [Nat.mul_one,sq_abs] using W.integrable_even_abs f 1
  simpa only [mul_one] using hi.mul_prod (integrable_const (μ:=arc) (1:ℝ))

def copy (f : L₀) := (copy_mem W f).toLp _

omit [IsProbabilityMeasure ρ] in
theorem copy_eval (f : L₀) : ⇑(copy W f) =ᵐ[ρ.prod arc] fun p => W.evaluate f p.1 :=
  (copy_mem W f).coeFn_toLp

theorem copy_inner (f g : L₀) :
    ⟪copy W f,copy W g⟫_ℝ = stop * ⟪f,g⟫_ℝ := by
  rw [L2.inner_def,← W.integral_noise_product]
  have h := integral_fun_fst (μ:=ρ) (ν:=arc) (fun x => W.evaluate f x * W.evaluate g x)
  rw [mass,smul_eq_mul] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards [copy_eval W f,copy_eval W g] with p hf hg
  rw [hf,hg,real_inner_comm]
  rfl

def copied : L₀ →ₗ[ℝ] Lp ℝ 2 (ρ.prod arc) where
  toFun := copy W
  map_add' f g := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,copy_inner]
    ring
  map_smul' c f := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simp only [RingHom.id_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,copy_inner]
    ring

theorem copied_norm (f : L₀) : ‖copied W f‖ ≤ Real.sqrt stop * ‖f‖ := by
  have h := copy_inner W f f
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  change ‖copy W f‖ ≤ _
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt stop_nonneg,h]) (by positivity)

def stamp : L₀ →L[ℝ] Lp ℝ 2 (ρ.prod arc) :=
  (copied W).mkContinuous (Real.sqrt stop) (copied_norm W)

theorem stamp_norm : ‖stamp W‖ ^ 2 ≤ stop :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((stamp W).opNorm_le_bound (Real.sqrt_nonneg stop) (copied_norm W)) 2).trans_eq
      (Real.sq_sqrt stop_nonneg)

theorem stamp_eval (f : L₀) : ⇑(stamp W f) =ᵐ[ρ.prod arc] fun p => W.evaluate f p.1 :=
  copy_eval W f

end
end Turn
end Critical.Tangent
