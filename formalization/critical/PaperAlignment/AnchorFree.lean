import PaperAlignment.AnchorNorm
import FixedMass.CumulantRealClockPrefix
import PAM4D.WilsonProjectedDuhamel

/-! Scale gain for free transport of the entire signed third variation.
The defect is measured in exactly the same five-relative-point norm. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Set
open private compactRelativeSmoothing4_continuous_for_projection from PAM4D.WilsonProjectedDuhamel

def transport (σ r R : ℝ) (f : Relative 3 → ℂ) :=
  compactRelativeSmoothing4 1 (σ * (R^2-r^2)) f

def transportError (σ r R : ℝ) (f g : Relative 3 → ℂ) :=
  expense 3 R (fun z => g z - transport σ r R f z)

theorem free_third {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r < R →
    ∀ f g : Relative 3 → ℂ, Continuous f → Continuous g →
    expense 3 R g ≤ C * (r/R)^2 * expense 3 r f + transportError σ r R f g := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_heatTransport (n:=5) (L:=1) hσ
  refine ⟨C,hC,fun {r R} hr hrR f g hf hg => ?_⟩
  have ht := mul_pos hσ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num : (2:ℕ) ≠ 0)))
  have hc : Continuous (transport σ r R f) := compactRelativeSmoothing4_continuous_for_projection ht hf
  obtain ⟨B,hB⟩ := (isCompact_range hf.norm).bddAbove
  have h₁ := h hr hrR (-2) f hf.measurable (fun z => hB (mem_range_self z))
  have he : (R/r)^(-2:ℤ) = (r/R)^2 := by
    rw [show (-2:ℤ) = -((2:ℕ):ℤ) by norm_num,zpow_neg,zpow_natCast,←inv_pow,inv_div]
  rw [he] at h₁
  exact (scaledCumulantNorm_le_add_jump (hr.trans hrR) (-2)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).trans
      (add_le_add h₁ le_rfl)

end Critical.Tangent.Anchored
end
