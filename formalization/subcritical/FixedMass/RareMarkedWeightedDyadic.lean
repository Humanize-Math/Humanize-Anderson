import FixedMass.RareMarkedDyadicLp

/-! The colored weighted Lp estimate with simultaneous dyadic retention
of the cell weight, as required for the marked source. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology

noncomputable section
namespace FixedMass

def centeredWeightedCellSum {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (w : I → ℝ) (Z : I → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i,w i*(Z i ω-∫ x,Z i x ∂μ)

theorem measurable_centeredWeightedCellSum {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) (w : I → ℝ) (Z : I → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) :
    Measurable (centeredWeightedCellSum μ w Z) :=
  Finset.measurable_sum _ fun i _ => measurable_const.mul ((hZ i).sub_const _)

set_option maxHeartbeats 2600000 in
theorem exists_eLpNorm_marked_weighted_dyadic_cells {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {M S D A n₀ : ℝ},
      0 < M → 0 < S → 0 ≤ D → 0 ≤ A → 1 ≤ n₀ →
      ∀ (w : I → ℝ), (∑ i, (w i)^2) ≤ S^2 →
      ∀ (X : I → Ω → ℝ) (Z : ℕ → I → Ω → ℝ), (∀ i, Measurable (X i)) →
      (∀ n i, Measurable (Z n i)) → (∀ n i, Integrable (Z n i) μ) →
      (∀ n i, (∫ x,Z n i x ∂μ) = ∫ x,X i x ∂μ) →
      (∀ n i, ∀ᵐ ω ∂μ, |X i ω-Z n i ω| ≤ A*Real.exp (-(γ*(2^n*n₀)))) →
      (∀ i (p : ℕ), 0 < p → eLpNorm (Z 0 i) p μ ≤ ENNReal.ofReal (M*Real.sqrt p)) →
      ∀ {C : ℕ → Type*} [∀ n, Fintype (C n)] (colour : ∀ n, I → C n),
      (∀ n, (Fintype.card (C n) : ℝ) ≤ D*(1+2^n*n₀)^4) →
      (∀ c, iIndepFun (fun i : {i // colour 0 i = c} => Z 0 i.1) μ) →
      (∀ n c, iIndepFun (fun i : {i // colour (n+1) i = c} => Z (n+1) i.1-Z n i.1) μ) →
      ∀ {p : ℕ}, 0 < p →
      eLpNorm (centeredWeightedCellSum μ w X) p μ ≤
        ENNReal.ofReal (B*D*S*Real.sqrt p*
          ((1+n₀)^4*M+(A+1)*Real.exp (-(γ*n₀/2)))) := by
  obtain ⟨B₀,hB₀,hTelescope⟩ := exists_eLpNorm_dyadic_approximants_le hγ 4
  let K := (1+2*Real.exp 1)*Real.sqrt (2*(rareMarkedCellVariance 1:ℝ))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let B := max K (2*K*B₀)
  have hB : 0 ≤ B := hK.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro Ω I _ _ μ _ M S D A n₀ hM hS hD hA hn₀ w hw X Z hX hZ hZI hMean hLocal hMom C _ colour
    hCard hInd hDiffInd p hp
  let X₀ := centeredWeightedCellSum μ w X
  let Y (n : ℕ) := centeredWeightedCellSum μ w (Z n)
  have hXm : Measurable X₀ := measurable_centeredWeightedCellSum μ w X hX
  have hYm (n : ℕ) : Measurable (Y n) := measurable_centeredWeightedCellSum μ w (Z n) (hZ n)
  let a (n : ℕ) := Real.exp (-(γ*(2^n*n₀)))
  have ha (n : ℕ) : 0 < a n := Real.exp_pos _
  have haDown (n : ℕ) : a (n+1) ≤ a n := by
    apply Real.exp_le_exp.mpr
    dsimp only [a]
    rw [pow_succ]
    have hn : 0 ≤ (2:ℝ)^n*n₀ := by positivity
    nlinarith only [mul_nonneg hγ.le hn]
  have hBase : eLpNorm (Y 0) p μ ≤ ENNReal.ofReal (K*D*S*Real.sqrt p*((1+n₀)^4*M)) := by
    have h := eLpNorm_rare_marked_weighted_cells_of_colour (colour 0) (Z 0) (hZ 0) hInd hM hS hMom w hw hp
    change eLpNorm (Y 0) p μ ≤ _ at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [rareMarkedCellVariance_sqrt_scale hM.le]
    have hC0 := hCard 0
    simp only [pow_zero,one_mul] at hC0
    exact (mul_le_mul_of_nonneg_right hC0 (by positivity)).trans_eq (by dsimp only [K]; ring)
  let Zdiff (n : ℕ) (i : I) := Z (n+1) i-Z n i
  have hDiffEq (n : ℕ) : Y (n+1)-Y n = centeredWeightedCellSum μ w (Zdiff n) := by
    funext ω
    dsimp only [Y,centeredWeightedCellSum,Pi.sub_apply,Zdiff]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_sub (hZI (n+1) i) (hZI n i)]
    ring
  have hDM (n : ℕ) : 0 < 2*(A+1)*a n := by positivity
  have hDiffMom (n : ℕ) (i : I) (q : ℕ) (hq : 0 < q) :
      eLpNorm (Zdiff n i) q μ ≤ ENNReal.ofReal ((2*(A+1)*a n)*Real.sqrt q) := by
    have hAe : ∀ᵐ ω ∂μ, ‖Zdiff n i ω‖ ≤ 2*(A+1)*a n := by
      filter_upwards [hLocal n i,hLocal (n+1) i] with ω hsmall hbig
      simp only [Zdiff,Pi.sub_apply,Real.norm_eq_abs]
      have h := abs_sub_le (Z (n+1) i ω) (X i ω) (Z n i ω)
      rw [abs_sub_comm (Z (n+1) i ω) (X i ω)] at h
      have hSum := add_le_add (hbig.trans (mul_le_mul_of_nonneg_left (haDown n) hA)) hsmall
      change _ ≤ A*a n+A*a n at hSum
      exact h.trans (hSum.trans (by nlinarith only [(ha n).le]))
    have hLp := eLpNorm_le_of_ae_bound (p := (q:ℝ≥0∞)) (μ := μ) hAe
    have hSqrt : (1:ℝ) ≤ Real.sqrt q := by
      simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (show (1:ℝ) ≤ (q:ℝ) by exact_mod_cast hq))
    have hLp' : eLpNorm (Zdiff n i) q μ ≤ ENNReal.ofReal (2*(A+1)*a n) := by
      simpa only [measure_univ,ENNReal.one_rpow,one_mul,mul_one] using hLp
    exact hLp'.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (hDM n).le hSqrt))
  have hInc (n : ℕ) : eLpNorm (Y (n+1)-Y n) p μ ≤
      ENNReal.ofReal ((2*K*D*S*Real.sqrt p*(A+1))*((1+2^(n+1)*n₀)^4*a n)) := by
    rw [hDiffEq]
    have h := eLpNorm_rare_marked_weighted_cells_of_colour (colour (n+1)) (Zdiff n)
      (fun i => (hZ (n+1) i).sub (hZ n i)) (hDiffInd n) (hDM n) hS (hDiffMom n) w hw hp
    change eLpNorm (centeredWeightedCellSum μ w (Zdiff n)) p μ ≤ _ at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [rareMarkedCellVariance_sqrt_scale (hDM n).le]
    exact (mul_le_mul_of_nonneg_right (hCard (n+1)) (by positivity)).trans_eq (by dsimp only [K]; ring)
  let ε (n : ℕ) := (∑ i, |w i|)*A*a n
  have hAe (n : ℕ) : ∀ᵐ ω ∂μ, |X₀ ω-Y n ω| ≤ ε n := by
    filter_upwards [ae_all_iff.2 (hLocal n)] with ω hω
    dsimp only [X₀,Y,centeredWeightedCellSum,ε]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = |∑ i,w i*(X i ω-Z n i ω)| := by
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hMean n i]; ring
      _ ≤ ∑ i, |w i*(X i ω-Z n i ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |w i| * (A*a n) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hT : Tendsto (fun n : ℕ => γ*(2^n*n₀)) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    simpa only [mul_assoc,mul_comm n₀ γ,mul_left_comm] using
      (h.atTop_mul_const (by positivity : 0 < γ*n₀))
  have hLim : Tendsto ε atTop (𝓝 0) := by
    have hNeg : Tendsto (fun n : ℕ => -(γ*(2^n*n₀))) atTop atBot := tendsto_neg_atTop_atBot.comp hT
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp hNeg).const_mul ((∑ i,|w i|)*A)
  have hp₁ : 1 ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  have H := hTelescope hp₁ X₀ Y hXm hYm hn₀ (show 0 ≤ K*D*S*Real.sqrt p*((1+n₀)^4*M) by positivity)
    (show 0 ≤ 2*K*D*S*Real.sqrt p*(A+1) by positivity) hBase hInc ε hLim hAe
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := mul_le_mul_of_nonneg_right (le_max_left K (2*K*B₀))
    (show 0 ≤ D*S*Real.sqrt p*((1+n₀)^4*M) by positivity)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right K (2*K*B₀))
    (show 0 ≤ D*S*Real.sqrt p*((A+1)*Real.exp (-(γ*n₀/2))) by positivity)
  dsimp only [B]
  nlinarith only [h1,h2]

end FixedMass
