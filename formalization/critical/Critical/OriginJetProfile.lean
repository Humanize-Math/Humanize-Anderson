import Critical.MeterDilationSlope
import Critical.ScoreCut

/-! The derivative for a logarithmic change of cutoff is itself a
dilated smooth compactly supported even function. -/
noncomputable section
namespace Critical.Shield.RollingNoise.Six
open PAM4D FixedMass MeasureTheory Set Topology Filter
open scoped FixedMass ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

variable (φ : UnitTorusMollifier)
local notation "E" => Coordinates 4

def jetProfile (z : E) := -velocity φ (1,z)

theorem jetProfile_smooth : ContDiff ℝ ∞ (jetProfile φ) := by
  have hh : ContDiffOn ℝ ∞ (dilation φ) pos := by
    have h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × E => z.1) pos :=
      contDiff_fst.contDiffOn
    have h₂ : ∀ z ∈ pos, (z.1:ℝ) ≠ 0 := fun _ hz => ne_of_gt hz
    exact ((h₁.pow 4).inv (fun z hz => pow_ne_zero _ (h₂ z hz))).mul
      (φ.smooth.comp_contDiffOn ((h₁.inv h₂).smul contDiff_snd.contDiffOn))
  have ho : IsOpen pos := isOpen_lt continuous_const continuous_fst
  have hv : ContDiffOn ℝ ∞ (velocity φ) pos :=
    (hh.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const
  exact (hv.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun z => show (1,z) ∈ pos from (zero_lt_one : (0:ℝ) < 1))).neg

theorem jetProfile_even (z : E) : jetProfile φ (-z) = jetProfile φ z := by
  have he : (fun t => realMollifierDilation4 t φ.φ (-z)) =
      (fun t => realMollifierDilation4 t φ.φ z) := by
    ext t
    simp [realMollifierDilation4,φ.even]
  have hl := derivative_at φ zero_lt_one (-z)
  rw [he] at hl
  exact congrArg Neg.neg (hl.unique (derivative_at φ zero_lt_one z))

theorem jetProfile_outside (z : E) (hz : φ.radius < ‖z‖) : jetProfile φ z = 0 := by
  rw [jetProfile,velocity_zero φ (show ((1:ℝ),z) ∈ pos from (zero_lt_one : (0:ℝ) < 1))
    (by simpa using hz),neg_zero]

theorem jetProfile_scale {x : ℝ} (hx : 0 < x) (z : E) :
    -x * velocity φ (x,z) = realMollifierDilation4 x (jetProfile φ) z := by
  have he : (fun t => realMollifierDilation4 (x*t) φ.φ z) =
      fun t => (x^4)⁻¹ * realMollifierDilation4 t φ.φ (x⁻¹ • z) := by
    funext t
    simp only [realMollifierDilation4,mul_pow,mul_inv_rev,smul_smul]
    ring
  have h₁ : HasDerivAt (fun t : ℝ => x*t) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).const_mul x
  have h₂ : HasDerivAt (fun t => realMollifierDilation4 (x*t) φ.φ z)
      (velocity φ (x,z)*x) 1 := by
    have hv := (derivative_at φ (show 0 < x*1 by positivity) z).comp (1:ℝ) h₁
    simp only [mul_one,Function.comp_def] at hv
    exact hv
  rw [he] at h₂
  have hd := h₂.unique ((derivative_at φ zero_lt_one (x⁻¹ • z)).const_mul (x^4)⁻¹)
  unfold realMollifierDilation4 jetProfile
  linear_combination -hd

theorem jetProfile_diagonal {a : ℝ} (ha : 0 < a) (u : Range a) (z : E) :
    (-(u:ℝ))*slope φ u u z = realMollifierDilation4 u (jetProfile φ) z := by
  rw [← jetProfile_scale φ (ha.trans_le u.property.1)]
  simp [slope,slide]

end Critical.Shield.RollingNoise.Six
