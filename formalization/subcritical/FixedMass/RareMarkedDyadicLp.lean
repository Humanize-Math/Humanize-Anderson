import FixedMass.RareMarkedDyadicExponential

/-! The dyadic localization remainder is summed after weighting the
colored independent cell moments, preserving the small spatial factor. -/

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

noncomputable section
namespace FixedMass

theorem exists_eLpNorm_dyadic_approximants_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {p : ℝ≥0∞}, 1 ≤ p →
      ∀ (X : Ω → ℝ) (Z : ℕ → Ω → ℝ), Measurable X → (∀ n, Measurable (Z n)) →
      ∀ {n₀ B D : ℝ}, 1 ≤ n₀ → 0 ≤ B → 0 ≤ D →
      eLpNorm (Z 0) p μ ≤ ENNReal.ofReal B →
      (∀ n, eLpNorm (Z (n+1)-Z n) p μ ≤
        ENNReal.ofReal (D*((1+2^(n+1)*n₀)^k*Real.exp (-(γ*(2^n*n₀)))))) →
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
      (∀ n, ∀ᵐ ω ∂μ, |X ω-Z n ω| ≤ ε n) →
      eLpNorm X p μ ≤ ENNReal.ofReal (B+D*C*Real.exp (-(γ*n₀/2))) := by
  obtain ⟨C,hC,hSum⟩ := exists_sum_dyadic_polynomial_exp_le hγ k
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ p hp X Z hX hZ n₀ B D hn₀ hB hD hBase hInc ε hε hClose
  let a (n : ℕ) := (1+2^(n+1)*n₀)^k*Real.exp (-(γ*(2^n*n₀)))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp only [a]; positivity
  have hPartial (n : ℕ) : eLpNorm (Z n) p μ ≤ ENNReal.ofReal (B+D*(∑ i ∈ Finset.range n,a i)) := by
    induction n with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using hBase
    | succ n ih =>
      have hEq : Z (n+1) = Z n+(Z (n+1)-Z n) := by abel
      rw [hEq]
      have hSm := eLpNorm_add_le (μ := μ) (hZ n).aestronglyMeasurable
        ((hZ (n+1)).sub (hZ n)).aestronglyMeasurable hp
      refine hSm.trans ((add_le_add ih (hInc n)).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hD (ha n)),Finset.sum_range_succ,mul_add,add_assoc]
  have hBound (n : ℕ) : eLpNorm (Z n) p μ ≤ ENNReal.ofReal (B+D*C*Real.exp (-(γ*n₀/2))) := by
    refine (hPartial n).trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add_left ((mul_le_mul_of_nonneg_left (hSum hn₀ n) hD).trans_eq (by ring)) B
  have hDiff (n : ℕ) : eLpNorm (X-Z n) p μ ≤ ENNReal.ofReal (ε n) := by
    have hAE : ∀ᵐ ω ∂μ, ‖(X-Z n) ω‖ ≤ ε n := (hClose n).mono fun ω hω => by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using hω
    have h := eLpNorm_le_of_ae_bound (p := p) (μ := μ) hAE
    simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using h
  let D₀ := ENNReal.ofReal (B+D*C*Real.exp (-(γ*n₀/2)))
  have hWhole (n : ℕ) : eLpNorm X p μ ≤ D₀+ENNReal.ofReal (ε n) := by
    have hEq : X = Z n+(X-Z n) := by abel
    rw [hEq]
    exact (eLpNorm_add_le (hZ n).aestronglyMeasurable (hX.sub (hZ n)).aestronglyMeasurable hp).trans
      (add_le_add (hBound n) (hDiff n))
  have hT : Tendsto (fun n => D₀+ENNReal.ofReal (ε n)) atTop (𝓝 D₀) := by
    simpa only [ENNReal.ofReal_zero,add_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε).const_add D₀
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hT hWhole

end FixedMass
