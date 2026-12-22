import Critical.ShortLimit
import Critical.ShortPair
import Critical.HeatJ

/-!
For the sign it suffices to retain the short heat integral and use
positivity for the two covariance pairings. This avoids replacing the
long heat integral by its infinite-volume limit. A single uniform
little-o scale controls three errors after multiplication by N².
-/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1700000

def signalSize (c ρ : ℝ) := Real.sqrt (c/Third.coefficient)*ρ

theorem signalSize_pos {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) : 0 < signalSize c ρ :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hc Third.coefficient_pos)) hρ

theorem signalSize_eq {c ρ : ℝ} (hc : 0 < c) :
    Third.coefficient*(signalSize c ρ)^2 = c*ρ^2 := by
  rw [signalSize,mul_pow,Real.sq_sqrt (div_pos hc Third.coefficient_pos).le,
    ← mul_assoc,mul_div_cancel₀ _ Third.coefficient_pos.ne']

theorem small_error {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (K : ℝ) :
    ∀ᶠ N in atTop, 7*(K*(N:ℝ)^(-1/100:ℝ)) ≤ c*ρ^2 := by
  have he : Tendsto (fun N : ℝ => N^(-1/100:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/100)
  have ht := (he.const_mul K).const_mul 7
  rw [mul_zero,mul_zero] at ht
  exact ht.eventually (ge_mem_nhds (mul_pos hc (sq_pos_of_pos hρ)))

namespace Random
variable {Z : Type*} [MeasurableSpace Z] (d : Random Z) (μ : Measure Z)

def cubic := ∫ ω, Third.center μ d.X ω^3 ∂μ

/-- Only the central-slot term, fourth connected term and term with
a mean need estimates. No covariance approximation for Q is used. -/
structure Cumulants (u : UnitTorusL2) (N K ρ : ℝ) : Prop where
  central : ∃ b : ℝ, ρ/N ≤ b ∧
    |d.cubic μ - 6*b^2*(⟪u,d.K u⟫_ℂ).re| ≤ K*N^(-1/100:ℝ)*(N⁻¹)^2
  fourth : |d.connected μ| ≤ K*N^(-1/100:ℝ)*(N⁻¹)^2
  third : |d.mixed μ (d.linear μ)| ≤ K*N^(-1/100:ℝ)*(N⁻¹)^2

variable {d μ} [IsProbabilityMeasure μ]

theorem Cumulants.signal {u : UnitTorusL2} {N K ρ c : ℝ}
    (h : d.Cumulants μ u N K ρ)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖d.V ω‖ ≤ C)
    (hJ : d.J.IsPositive) (hN : 0 < N) (hc : 0 < c) (hρ : 0 < ρ)
    (hK : c ≤ (⟪u,d.K u⟫_ℂ).re)
    (hsmall : 7*(K*N^(-1/100:ℝ)) ≤ c*ρ^2) :
    Third.Signal (d.cubic μ) (d.mixed μ d.Q) (signalSize c ρ / N)
      (Third.coefficient * (signalSize c ρ)^2/16) N⁻¹ := by
  obtain ⟨b,hm,he⟩ := h.central
  have hp : 0 ≤ d.form (d.cov μ) (d.cov μ) := by
    rw [form,← inner_conj_symm,Complex.conj_re]
    exact hJ.2 _
  have hu : (ρ/N)^2*c ≤ b^2 * (⟪u,d.K u⟫_ℂ).re :=
    mul_le_mul (pow_le_pow_left₀ (div_pos hρ hN).le hm 2) hK hc.le (sq_nonneg _)
  have hl := mul_le_mul_of_nonneg_right hsmall (sq_nonneg N⁻¹)
  unfold Third.Signal
  rw [d.decompose μ hb,div_eq_mul_inv,mul_pow,← mul_assoc,signalSize_eq hc]
  rw [div_eq_mul_inv] at hu
  linarith only [hu,hp,hl,(abs_le.mp he).1,(abs_le.mp h.fourth).1,(abs_le.mp h.third).1,
    mul_nonneg (mul_nonneg hc.le (sq_nonneg ρ)) (sq_nonneg N⁻¹)]

end Random

namespace ShortAt
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

theorem J_positive : (y.random hw h₁ z).J.IsPositive :=
  HeatVectors.J_positive hw (Real.rpow_pos_of_pos (zero_lt_one.trans_le b.param.hn) (1/50:ℝ)) z

theorem J_norm : ‖(y.random hw h₁ z).J‖ ≤ 1+(N^(1/50:ℝ))^2 :=
  HeatVectors.J_norm hw (Real.rpow_pos_of_pos (zero_lt_one.trans_le b.param.hn) (1/50:ℝ)) z

end ShortAt
end Critical.ShortTest
