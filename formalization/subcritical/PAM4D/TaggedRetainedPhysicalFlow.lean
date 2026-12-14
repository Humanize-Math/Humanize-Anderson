import PAM4D.TaggedBanachFlow
import PAM4D.TaggedPhysicalFlow

open Finset MeasureTheory Set
open scoped BigOperators Interval

noncomputable section

namespace PAM4D

/-- The two formal roles retain their own tags even when the masses coincide. -/
def taggedInitialPolynomial (h : ℝ) (i j : Fin 2) : TagPolynomial :=
  MvPolynomial.C (h : ℂ) * MvPolynomial.X i * MvPolynomial.X j

/-- Initial covariance in the finite total-degree tag algebra. -/
def taggedRetainedInitial (M : ℕ) (h : ℝ) : Fin 2 → Fin 2 → TaggedL1Algebra M :=
  taggedL1Matrix M (taggedInitialPolynomial h)

private def taggedInitialDegree (i j : Fin 2) : ℕ × ℕ :=
  ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0),
    (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0))

private theorem taggedInitialPolynomial_eq_monomial (h : ℝ) (i j : Fin 2) :
    taggedInitialPolynomial h i j = MvPolynomial.monomial (covarianceTag (taggedInitialDegree i j)) (h : ℂ) := by
  have hDegree :
      Finsupp.single i 1 + Finsupp.single j 1 = covarianceTag (taggedInitialDegree i j) := by
    ext v
    fin_cases i <;> fin_cases j <;> fin_cases v <;>
      norm_num [taggedInitialDegree, covarianceTag, Finsupp.single_apply]
  unfold taggedInitialPolynomial
  rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hDegree,
    MvPolynomial.C_mul_monomial, mul_one]

/-- Each leading diagonal or mixed tag has exactly the physical initial norm. -/
theorem taggedRetainedInitial_entry_norm {M : ℕ} (hM : 2 ≤ M) (h : ℝ) (i j : Fin 2) :
    ‖taggedRetainedInitial M h i j‖ = |h| := by
  let d := taggedInitialDegree i j
  have hDegree : d.1 + d.2 = 2 := by fin_cases i <;> fin_cases j <;> decide
  have hd : d ∈ covarianceDegrees M := mem_covarianceDegrees.mpr (by rw [hDegree]; exact hM)
  change ‖taggedL1Mk M (taggedInitialPolynomial h i j)‖ = _
  rw [norm_taggedL1Mk, taggedInitialPolynomial_eq_monomial]
  unfold taggedCovarianceNorm
  rw [sum_eq_single d]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl, Complex.norm_real, Real.norm_eq_abs]
  · intro p _ hp
    have hne : covarianceTag d ≠ covarianceTag p := fun h => hp (covarianceTag_injective h.symm)
    rw [MvPolynomial.coeff_monomial, if_neg hne, norm_zero]
  · exact fun hn => (hn hd).elim

theorem taggedRetainedInitial_norm_le {M : ℕ} (hM : 2 ≤ M) {h : ℝ} (hh : 0 ≤ h) :
    ‖taggedRetainedInitial M h‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg hh).mpr fun i => (pi_norm_le_iff_of_nonneg hh).mpr fun j => ?_
  rw [taggedRetainedInitial_entry_norm hM, abs_of_nonneg hh]

set_option maxHeartbeats 400000 in
/-- The projected physical trajectory with its two actual tags satisfies the
    short-clock and terminal comparison. The error budget is obtained from
    the third-profile transport and the backward mean defect. -/
theorem taggedRetainedPhysical_short_and_terminal_rate (M : ℕ) (hM : 2 ≤ M)
    {R P D Cζ Dζ : ℝ} (hR : 2 ≤ R) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hCζ : 0 ≤ Cζ) (hDζ : 0 ≤ Dζ) :
    let c : ℝ := 2 * (16 * Real.pi ^ 2)⁻¹
    ∃ forcing : ℝ, 0 ≤ forcing ∧
      ∀ {L ε h B τ T κ entry tail Δ : ℝ}, 1 ≤ L → 0 < ε → 0 < h → 0 ≤ B →
      0 ≤ τ → τ ≤ T → T - τ ≤ Δ → τ * h ≤ κ →
      ε ^ 2 * Real.exp (2 * τ) ≤ 1 / 2 →
      8 * |c| * (2 * h) * (2 * h) * τ ≤ h → 0 ≤ entry → 0 ≤ tail →
      ∀ (m : Fin 2 → ℂ), (∀ i, 0 ≤ (m i).re) → (∀ i, ‖m i‖ ≤ B) →
      ∀ (a ζ f : ℝ → Fin 2 → TaggedL1Algebra M)
        (b E db : ℝ → Fin 2 → Fin 2 → TaggedL1Algebra M),
        Continuous a → Continuous b → Continuous E → Continuous ζ → (∀ i, Continuous fun t => f t i) →
        (∀ t ∈ Icc 0 τ, ‖b t‖ ≤ R * h) →
        (∀ t ∈ Icc 0 τ, ∀ i, a t i = -((16 * Real.pi ^ 2)⁻¹ • b t i i) + ζ t i) →
        (∀ t ∈ Icc 0 τ, ∀ i, HasDerivAt (fun v => ζ v i) ((2 : ℝ) • ζ t i + f t i) t) →
        (∀ i, ‖ζ τ i‖ ≤ Dζ * h) →
        (∀ t ∈ Icc 0 τ, ∀ i, ‖f t i‖ ≤ Cζ * h * (Real.exp (-2 * t) +
          min 2 (B * (ε ^ 2 * Real.exp (2 * t))) +
          Real.exp (-((1 / 16) * L ^ 2 / (ε ^ 2 * Real.exp (2 * t)))) + h)) →
        (∀ t ∈ Icc 0 τ, ‖E t‖ ≤ D * (h ^ 2 * arityKernel P 3 t +
          ∫ v in (0 : ℝ)..t, arityKernel P 3 (t - v) * taggedThirdSource h B ε v)) →
        ‖b 0 - taggedRetainedInitial M h‖ ≤ entry * h ^ 2 →
        (∀ t ∈ Ico 0 τ, let s := ε ^ 2 * Real.exp (2 * t)
          HasDerivWithinAt b
            (projectedTaggedCovariance (taggedHeatI L s) (taggedHeatJ L s)
              (fun i => Complex.exp (-(m i) * (s : ℂ))) (a t) (b t) (E t)) (Ici t) t) →
        (∀ t ∈ Ico τ T, HasDerivWithinAt b (db t) (Ici t) t) →
        (∀ t ∈ Ico τ T, ‖db t‖ ≤ tail * h ^ 2) →
        let Λ := 1 + Real.log (2 + B)
        ∃ u : ℝ → Fin 2 → Fin 2 → TaggedL1Algebra M, u 0 = taggedRetainedInitial M h ∧ Continuous u ∧
          (∀ t ∈ Icc 0 τ, ‖u t‖ ≤ 2 * h) ∧
          (∀ t ∈ Ico 0 τ, HasDerivWithinAt u (taggedField c (u t)) (Ici t) t) ∧
          (∀ t ∈ Icc 0 τ, ‖b t - u t‖ ≤ (entry + forcing * (1 + κ)) *
            Real.exp ((8 * |c| * R) * κ) * (h ^ 2 * Λ)) ∧
          ‖b T - u τ‖ ≤ ((entry + forcing * (1 + κ)) *
            Real.exp ((8 * |c| * R) * κ) + tail * Δ) * (h ^ 2 * Λ) := by
  let D' := 2 * (D * Real.exp (3 * P ^ 2))
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  obtain ⟨forcing,hforcing,hResidual⟩ :=
    taggedPhysicalCovarianceResidual_integral (A := TaggedL1Algebra M)
      ((by norm_num : (0 : ℝ) ≤ 2).trans hR) hD' hCζ hDζ
  refine ⟨forcing,hforcing,?_⟩
  intro L ε h B τ T κ entry tail Δ hL hε hh hB hτ hτT hΔ hκ hScale hSmall hEntry hTail
    m hm hmB a ζ f b E db ha hb hE hζ hf hRadius hMean hDeriv hTerm hSource hTransport hEntry0 hODE hTailODE hTailBound
  letI : Fact (0 < L) := ⟨zero_lt_one.trans_le hL⟩
  let c : ℝ := 2 * (16 * Real.pi ^ 2)⁻¹
  let s (t : ℝ) := ε ^ 2 * Real.exp (2 * t)
  let Λ := 1 + Real.log (2 + B)
  let residual (t : ℝ) := taggedPhysicalCovarianceResidual L (s t) m (a t) (b t) (E t)
  have hLog : 0 ≤ Real.log (2 + B) := Real.log_nonneg (by linarith)
  have hMeasE := hE.norm.intervalIntegrable (μ := volume) 0 τ
  have hThird := taggedThirdRemainder_short_integral hP hD hh.le hB hτ
    (hScale.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) hMeasE hTransport
  have hEB : (∫ t in (0 : ℝ)..τ, ‖E t‖) ≤ D' * (h ^ 2 * Λ + τ * h ^ 3) := by
    refine hThird.trans ?_
    have hCoeff : h ^ 2 * (3 / 2 + 2 * Real.log (2 + B)) + τ * h ^ 3 ≤
        2 * (h ^ 2 * Λ + τ * h ^ 3) := by
      dsimp [Λ]
      nlinarith only [sq_nonneg h, mul_nonneg hτ (pow_nonneg hh.le 3)]
    exact (mul_le_mul_of_nonneg_left hCoeff (by positivity)).trans_eq (by dsimp [D']; ring)
  have hBres : (∫ t in (0 : ℝ)..τ, ‖residual t‖) ≤ forcing * (h ^ 2 * Λ + τ * h ^ 3) :=
    hResidual hL hε hh.le hB hτ hScale m hm hmB a ζ f b E ha hb hE hζ hf hRadius hMean
      hDeriv hTerm hSource hEB
  have hres : Continuous residual :=
    taggedPhysicalCovarianceResidual_continuous L (by unfold s; fun_prop)
      (fun t => by unfold s; positivity) m ha hb hE
  have hODE' (t : ℝ) (ht : t ∈ Ico 0 τ) :
      HasDerivWithinAt b (taggedField c (b t) + residual t) (Ici t) t := by
    change HasDerivWithinAt b (taggedField c (b t) +
      (projectedTaggedCovariance (taggedHeatI L (s t)) (taggedHeatJ L (s t))
        (fun i => Complex.exp (-(m i) * (s t : ℂ))) (a t) (b t) (E t) - taggedField c (b t))) (Ici t) t
    have hCancel (x y : Fin 2 → Fin 2 → TaggedL1Algebra M) : x + (y - x) = y := by abel
    rw [hCancel]
    exact hODE t ht
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right hLog
  exact taggedFlow_short_and_terminal_rate hc hR hh hΛ hτ hτT hΔ hκ
    hSmall hEntry hforcing hTail (taggedRetainedInitial_norm_le hM hh.le) hEntry0
    hb.continuousOn hres hBres (fun t ht => hRadius t (Ico_subset_Icc_self ht)) hODE' hTailODE hTailBound

end PAM4D
