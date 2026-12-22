import Critical.AlarmFluxCell
import Critical.JointOffRare

/-! A bounded jump supported up to exponentially small tails
satisfies the sub-Gaussian marked cell estimate for all moments.
For orders above the logarithmic cutoff the uniform bound suffices. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


variable {A b L : ℝ} {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

theorem rare (hA : 0 ≤ A) (hb : 0 < b) (hl : 1 ≤ L)
    {X : Z → ℝ} (hm : Measurable X) (hu : ∀ z, |X z| ≤ A)
    {E : Set Z} (he : μ.real E ≤ Real.exp (-(b*L)))
    (hs : ∀ z ∉ E, |X z| ≤ A*Real.exp (-(b*L))) {p : ℕ} (hp : 0 < p) :
    Integrable (fun z => |X z|^p) μ ∧ (∫ z, |X z|^p ∂μ) ≤
      ((A+2*A/b)*amount L (1/Real.sqrt L) p)^p := by
  obtain ⟨hi,h⟩ := rare_moment hA hb hl hm hu he hs hp 0
  have hL := zero_lt_one.trans_le hl
  have hL' := Real.sqrt_pos.mpr hL
  have hl' := Increment.small_nonneg hl 8
  refine ⟨hi,?_⟩
  rcases le_total L (p:ℝ) with hh|hh
  · have hh' : 1 ≤ amount L (1/Real.sqrt L) p := by
      unfold amount
      refine le_trans ?_ (le_add_of_nonneg_left hl')
      rw [one_div,← div_eq_inv_mul,le_div_iff₀ hL',one_mul]
      exact Real.sqrt_le_sqrt hh
    have hu' := integral_mono hi (integrable_const (μ := μ) (A^p))
      (fun z => pow_le_pow_left₀ (abs_nonneg _) (hu z) p)
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at hu'
    exact hu'.trans (pow_le_pow_left₀ hA
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*A/b)).trans
        (le_mul_of_one_le_right (by positivity) hh')) p)
  · have h₁ : 1/L ≤ Increment.small L 8 := by
      refine (one_div_le_one_div_of_le hL' (Real.sqrt_le_iff.mpr ⟨hL.le,by nlinarith⟩)).trans ?_
      exact le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hl)))
    have h₂ : (p:ℝ)/L ≤ 1/Real.sqrt L*Real.sqrt p := by
      rw [one_div,← div_eq_inv_mul,← Real.sqrt_div (by positivity)]
      apply Real.le_sqrt_of_sq_le
      rw [sq]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hL).mpr hh)
    refine h.trans (pow_le_pow_left₀ (by unfold scalar; positivity) ?_ p)
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 2*A/b)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA)
      (bound hl (by positivity : 0 ≤ 1/Real.sqrt L) p))
    unfold scalar
    rw [pow_zero,mul_one]
    exact (le_of_eq (by ring)).trans h₃

end Critical.Shield.Alarm.OffBall.Source.Mark

