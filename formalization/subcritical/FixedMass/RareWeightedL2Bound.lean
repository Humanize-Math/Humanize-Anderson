import FixedMass.RareWeightedProbeNorm
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The polynomial test weight controls L² uniformly over compact
supports, including the finitely many larger retained scales. -/

open Function MeasureTheory PAM4D Set
open scoped ENNReal

noncomputable section
namespace FixedMass

theorem exists_rareWeightedL2_bound :
    ∃ B ≥ 0, ∀ (u : EuclideanRealL2) {A : ℝ},
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), (1+‖x‖)^12*‖u x‖ ≤ A) → ‖u‖ ≤ B*A := by
  let w (x : Coordinates 4) := ((1+‖x‖)^12)⁻¹
  have hwC : Continuous w := ((continuous_const.add continuous_norm).pow 12).inv₀ (by intro; positivity)
  have hwI : Integrable (fun x ↦ (w x)^2) := by
    have hI := integrable_one_add_norm (μ := (volume : Measure (Coordinates 4)))
      (r := 24) (by norm_num [Module.finrank_pi_fintype])
    refine hI.congr (.of_forall fun x ↦ ?_)
    dsimp only [w]
    rw [inv_pow,← pow_mul]
    change (1+‖x‖)^(-(24:ℝ)) = ((1+‖x‖)^(24:ℕ))⁻¹
    rw [Real.rpow_neg (by positivity : 0 ≤ 1+‖x‖),← Real.rpow_natCast (1+‖x‖) 24] <;> norm_num
  have hw : MemLp w 2 volume := (memLp_two_iff_integrable_sq hwC.aestronglyMeasurable).2 hwI
  let z := hw.toLp w
  refine ⟨‖z‖,norm_nonneg _,fun u A hu ↦ ?_⟩
  rw [mul_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hu,hw.coeFn_toLp] with x hx hz
  have hW : 0 < (1+‖x‖)^12 := by positivity
  change z x = w x at hz
  rw [hz,Real.norm_of_nonneg (inv_nonneg.mpr hW.le),← div_eq_mul_inv]
  exact (le_div_iff₀ hW).mpr (by simpa only [mul_comm] using hx)

end FixedMass
