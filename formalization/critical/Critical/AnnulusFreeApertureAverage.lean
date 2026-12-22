import Critical.AnnulusFreeApertureLoss
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory Set Filter
set_option maxHeartbeats 440000

variable {Ω E : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {B : ℝ}

theorem aperture_average (hm : m ≤ m₀)
    {F : Ω → E} (h : Even.Bound μ 2 F B) :
    Even.Bound μ 2 (μ[F|m]) B := by
  have hr : MemLp (fun z => ‖F z‖) 2 μ := by simpa using h.norm.mem
  have hi := h.mem.integrable (by norm_num)
  have he : ∀ᵐ z ∂μ, ‖μ[F|m] z‖ ≤ ‖μ[(fun x => ‖F x‖)|m] z‖ := by
    filter_upwards [condExp_ae_eq_integral_condExpKernel hm hi,
      condExp_ae_eq_integral_condExpKernel hm hi.norm] with z h₁ h₂
    rw [h₁,h₂]
    exact (norm_integral_le_integral_norm _).trans (le_abs_self _)
  have ht := eLpNorm_condExpL2_le (𝕜:=ℝ) hm (hr.toLp _)
  rw [eLpNorm_congr_ae (hr.condExpL2_ae_eq_condExp (𝕜:=ℝ) hm),
    eLpNorm_congr_ae hr.coeFn_toLp] at ht
  exact ⟨h.pos,(stronglyMeasurable_condExp.mono hm).aestronglyMeasurable,
    (eLpNorm_mono_ae he).trans (by simpa using ht.trans (by simpa using h.norm.upper))⟩

omit [IsFiniteMeasure μ] [StandardBorelSpace Ω] [CompleteSpace E] [NormedSpace ℝ E] in
theorem aperture_product {D : Type*} [NormedAddCommGroup D] {Y : Ω → D} {F : Ω → E}
    {M : ℝ} (hf : Even.Bound μ 2 F M) (hy : Even.Bound μ 2 Y B) :
    (∫ z, ‖F z‖ * ‖Y z‖ ∂μ) ≤ M*B := by
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun z => ‖F z‖) (g:=fun z => ‖Y z‖) (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun _ => norm_nonneg _) (by simpa using hf.norm.mem) (by simpa using hy.norm.mem)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at ht
  exact ht.trans (mul_le_mul (Real.sqrt_le_iff.mpr ⟨hf.pos,hf.moment (by decide)⟩)
    (Real.sqrt_le_iff.mpr ⟨hy.pos,hy.moment (by decide)⟩) (by positivity) hf.pos)

end Critical.Tangent.FreeSum
