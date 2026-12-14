import FixedMass.NonlinearBernsteinLocalApprox

/-! Passing from the finite-list Bernstein estimate to the logarithmic
single-increment rate without changing the tested random variable. -/

open MeasureTheory Set

noncomputable section
namespace FixedMass

theorem measure_bernstein_single_increment_rate
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Ω → ℝ)
    {H L z q J u M M₀ v V₀ S D T d E E₀ : ℝ} (p₀ : ℕ)
    (hH : 0 ≤ H) (hL : 0 < L) (hz : 0 ≤ z) (hq : 0 ≤ q) (hJ : 0 ≤ J) (hu : 0 ≤ u)
    (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hMlog : M ≤ M₀*u^4) (hMexp : M ≤ Real.exp (L*z^2))
    (hv : 0 ≤ v) (hV : v ≤ V₀) (hS : 0 ≤ S) (hD : 0 ≤ D) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (hLog : 0 ≤ 1+Real.log L)
    (hSc : T ≤ H*S*(1+Real.log L)^p₀/L) (hDc : d ≤ H*D/L)
    (hE₀ : 0 ≤ E₀) (hE : E ≤ H*E₀*(z^2*q^3))
    (hb :
      let τ := (J+1)*L*z^2
      let cabs := 16*Real.exp 5
      let A := (8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*T*Real.sqrt (v*τ) +
        8*cabs*d*((3:ℝ)^6*q^2)*τ
      μ.real {ω | M*A+E < |Z ω|} ≤ 4*M*Real.exp (-τ)) :
    let cabs := 16*Real.exp 5
    let C₁ := M₀*(8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs)*S*Real.sqrt (V₀*(J+1))
    let C₂ := M₀*8*cabs*D*(3:ℝ)^6*(J+1)
    μ.real {ω | (C₁+C₂+E₀)*H*(u^4*((z/Real.sqrt L)*(1+Real.log L)^p₀+z^2*q^2)+z^2*q^3)
      < |Z ω|} ≤ 4*Real.exp (-(J*L*z^2)) := by
  intro cabs C₁ C₂
  let τ := (J+1)*L*z^2
  let logp := (1+Real.log L)^p₀
  let c := 8*Real.sqrt (Real.exp 1)+2*Real.sqrt 2*cabs
  let a := c*T*Real.sqrt (v*τ)+8*cabs*d*((3:ℝ)^6*q^2)*τ
  have hc : 0 ≤ c := by dsimp only [c,cabs]; positivity
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hV₀ : 0 ≤ V₀ := hv.trans hV
  have hLog₀ : 0 ≤ logp := pow_nonneg hLog _
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁,cabs]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂,cabs]; positivity
  have hRoot : Real.sqrt (v*τ) ≤ Real.sqrt (V₀*(J+1))*Real.sqrt L*z := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hV hτ)).trans_eq ?_
    rw [show V₀*τ = (V₀*(J+1))*(L*z^2) by dsimp only [τ]; ring,
      Real.sqrt_mul (show 0 ≤ V₀*(J+1) by positivity),Real.sqrt_mul hL.le,Real.sqrt_sq hz]
    ring
  have hRatio : Real.sqrt L/L = (Real.sqrt L)⁻¹ := by
    apply (div_eq_iff hL.ne').2
    calc
      _ = (Real.sqrt L)⁻¹*(Real.sqrt L)^2 := by
        rw [pow_two,← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 hL).ne',one_mul]
      _ = _ := by rw [Real.sq_sqrt hL.le]
  have hA₁ : M*(c*T*Real.sqrt (v*τ)) ≤ H*C₁*u^4*(z/Real.sqrt L)*logp := by
    refine (mul_le_mul hMlog (mul_le_mul (mul_le_mul_of_nonneg_left hSc hc)
      hRoot (Real.sqrt_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    calc
      _ = H*C₁*u^4*z*logp*(Real.sqrt L/L) := by dsimp only [C₁,c,logp]; ring
      _ = _ := by rw [hRatio,div_eq_mul_inv z _]; ring
  have hA₂ : M*(8*cabs*d*((3:ℝ)^6*q^2)*τ) ≤ H*C₂*u^4*(z^2*q^2) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDc (show 0 ≤ 8*cabs by dsimp only [cabs]; positivity))
      (show 0 ≤ (3:ℝ)^6*q^2 by positivity)) hτ
    refine (mul_le_mul hMlog hh (by dsimp only [cabs]; positivity) (by positivity)).trans_eq ?_
    dsimp only [C₂,τ]
    field_simp [hL.ne'] <;> ring
  have hTotal : M*a+E ≤ (C₁+C₂+E₀)*H*(u^4*((z/Real.sqrt L)*logp+z^2*q^2)+z^2*q^3) := by
    dsimp only [a]
    rw [mul_add]
    refine (add_le_add (add_le_add hA₁ hA₂) hE).trans ?_
    have hExtra : 0 ≤ H*u^4*((C₂+E₀)*(z/Real.sqrt L)*logp+(C₁+E₀)*(z^2*q^2)) +
        H*(C₁+C₂)*(z^2*q^3) := by positivity
    nlinarith only [hExtra]
  change μ.real {ω | M*a+E < |Z ω|} ≤ 4*M*Real.exp (-τ) at hb
  refine (measureReal_mono (fun _ hp ↦ hTotal.trans_lt hp)).trans (hb.trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMexp (by norm_num)) (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  dsimp only [τ]
  ring

end FixedMass
