import Critical.AnnulusFreeAverages

noncomputable section
namespace Critical.Tangent.FreeSum.Response
open MeasureTheory
set_option maxHeartbeats 370000

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {F : Ω → ℝ} {D : Ω → E →L[ℝ] ℝ}

namespace Identities
variable {b : Response μ n E}

variable (p : b.Identities F D)

include p

theorem paired_signed {Y : Ω → ℝ} {m ε : ℝ}
    (hi : Integrable (fun z => Y z * F z) μ)
    (hu : |∫ z, (b.derivative z - D z) (b.vector z) ∂μ| ≤ ε/4)
    (hs : |∫ z, (total b.Y z - Y z) * F z ∂μ| ≤ ε/4)
    (hm : m = 2 * ∫ z, Y z * F z ∂μ) : |b.variation-m| ≤ ε := by
  have h₁ : |(∫ z, b.derivative z (b.vector z) ∂μ) -
      ∫ z, D z (b.vector z) ∂μ| ≤ ε/4 := by
    rw [← integral_sub b.integrable_scalar p.full_response]

    simpa only [ContinuousLinearMap.sub_apply] using hu
  have h₂ : |(∫ z, total b.Y z * F z ∂μ) -
      ∫ z, Y z * F z ∂μ| ≤ ε/4 := by
    rw [← integral_sub p.full_signal hi]

    simpa only [sub_mul] using hs
  rw [p.full_integral] at h₁
  rw [variation,hm]
  simp_rw [← b.scalar_apply]
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx := abs_sub_le (∫ z, b.derivative z (b.vector z) ∂μ)
    (∫ z, total b.Y z * F z ∂μ) (∫ z, Y z * F z ∂μ)
  linarith only [hx,h₁,h₂]

end Identities

theorem slope_signed {b : Response μ n E} {d₀ ε : ℝ}
    (hi : Integrable (fun z => D z b.constantMode) μ)
    (hu : |∫ z, (b.derivative z - D z) b.constantMode ∂μ| ≤ ε)
    (hd : d₀ = ∫ z, D z b.constantMode ∂μ) : |b.slope-d₀| ≤ ε := by
  rw [slope,hd]
  simp_rw [← b.derivative_apply]
  rw [← integral_sub b.integrable_constant hi]

  simpa only [ContinuousLinearMap.sub_apply] using hu

end Critical.Tangent.FreeSum.Response
