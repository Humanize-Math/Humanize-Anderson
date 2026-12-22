import PAM4D.WilsonUVBareMassDilation
import PAM4D.UVNoiseDilation
import PAM4D.UVStochasticBareEntry

/-!
# Physical bare coefficient discrepancy at the Wilson entry
-/

open Function MeasureTheory Polynomial Finset
open scoped BigOperators Classical ContinuousMap Polynomial ENNReal

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem wilsonActualBareEntry_discrepancy (p : ℕ) {κ : ℝ} (hκ : 0 < κ) {φ : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L ε ρ γ δ : ℝ}
      [Fact (0 < L)] [Fact (0 < L/ε)] (hL : 1 ≤ L) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hερ : ε ≤ ρ)
      (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
      (hφε : Continuous (uvDilationRealMollifier ε φ)) (hcφε : HasCompactSupport (uvDilationRealMollifier ε φ))
      {B B' : ℝ} (hM : Measurable (torusRealMollifier L (uvDilationRealMollifier ε φ)))
      (hB : ∀ a, |torusRealMollifier L (uvDilationRealMollifier ε φ) a| ≤ B)
      (hM' : Measurable (torusRealMollifier (L/ε) φ))
      (hB' : ∀ a, |torusRealMollifier (L/ε) φ a| ≤ B')
      (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (uncurry ξ))
      (hVer : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hM hB x))
      (A : Ω → C(PAMTorus L,ℂ)) (hA : ∀ᵐ ω ∂P, ∀ x, A ω x = (ξ x ω : ℂ))
      {u : ℂ} (hu : ‖u‖ = 1) (hκu : κ ≤ u.re)
      (M : ℕ) (hM₂ : 2 ≤ M) (m g : ℂ) (Q : ℂ[X])
      (hm : 0 ≤ (m * u).re) (hQ : VanishesBelow 2 Q) {h q : ℝ},
      ‖g‖ ^ 2 ≤ h → uvTruncatedCoefficientL1 M (uvDilationBare ε Q) ≤ q →
      C ^ 2 * ((M : ℝ) + 1) * h ≤ 1/2 → C * q ≤ 1/2 →
      let G := monomial 1 g
      let F (n : ℕ) := wilsonLogEndpointDensity (P := P) hu (hκ.trans_le hκu)
        (fun _ : Fin 1 ↦ m) (fun _ ↦ G) (fun _ ↦ Q) (fun _ ↦ M) (fun _ ↦ n)
        (ρ := ρ) (γ := γ) hε hδ A 0
      let l (n : ℕ) := ε ^ 2 • ∫ z : Fin 1 → PAMTorus L, wilsonEndpointRelativeProfile wilsonMeanEndpointOrder (F n) z
      (∑ n ∈ Finset.range (M+1), ‖l n + (uvDilationBare ε Q).coeff n‖) ≤ 4 * C ^ 4 * (h + q ^ 2) ∧
      uvTruncatedCoefficientL1 M (uvDilationBare ε Q) ≤ 4 * C ^ 4 * (h + q ^ 2) +
        ∑ n ∈ Finset.univ.filter (fun n : Fin (M+1) ↦ 0 < (n : ℕ)), ‖l n‖ := by
  obtain ⟨C,hC,hUnit⟩ := uvArityRetainedWhiteEntry4_bareMass_bound (P := P) p hκ hφ hcφ
  refine ⟨C,hC,?_⟩
  intro L ε ρ γ δ _ _ hL hε hε₁ hερ hδ hδ₁ W hφε hcφε B B' hM hB hM' hB' ξ hξ hVer A hA u hu hκu M hM₂
    m g Q hm hQ h q hg hqM hSmall hBare G F l
  let e := torusUVDilation L ε
  let huRe := hκ.trans_le hκu
  have hG : VanishesBelow 1 G := fun i hi ↦ coeff_monomial_of_ne _ (Nat.ne_of_gt hi)
  let W' := uvDilationWhiteNoise hε W
  let ξ' (x : PAMTorus (L/ε)) (ω : Ω) := ε ^ 2 * ξ (e x) ω
  let A' (ω : Ω) := uvDilationSample (ε := ε) (A ω)
  have hξ' : Measurable (uncurry ξ') := measurable_const.mul
    (hξ.comp ((e.continuous.measurable.comp measurable_fst).prodMk measurable_snd))
  have hVer' (x : PAMTorus (L/ε)) : ξ' x =ᵐ[P] W'.evaluate (mollifierNoiseTest hM' hB' x) := by
    have h : ξ' x =ᵐ[P] fun ω ↦ ε ^ 2 * W.evaluate (mollifierNoiseTest hM hB (e x)) ω :=
      (hVer (e x)).mono fun _ hω ↦ congrArg (fun r : ℝ ↦ ε ^ 2 * r) hω
    exact Filter.EventuallyEq.trans h (uvDilationNoise_ae_evaluate hε W φ hM hB hM' hB' x)
  have hA' : ∀ᵐ ω ∂P, ∀ x, A' ω x = (ξ' x ω : ℂ) := hA.mono fun ω hω x ↦ by
    change (ε : ℂ) ^ 2 * A ω (e x) = (((ε ^ 2 * ξ (e x) ω) : ℝ) : ℂ)
    rw [hω]
    push_cast
    rfl
  have hL' : 1 ≤ L/ε := (le_div_iff₀ hε).mpr (by simpa using hε₁.trans hL)
  let m' := (ε:ℂ)^2 * m
  let Q' := uvDilationBare ε Q
  have hm' : 0 ≤ (m' * u).re := by
    simpa only [m', mul_assoc, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using mul_nonneg (sq_nonneg ε) hm
  have hQ' : VanishesBelow 2 Q' := by
    intro j hj
    simp only [Q',uvDilationBare,Polynomial.coeff_smul,hQ _ hj,smul_zero]
  have hF (n : ℕ) : Continuous (F n) := (wilsonLogEndpointDensity_continuous_stationary_even hL W hφε hcφε hM hB
    ξ hξ hVer A hA hu huRe (fun _ : Fin 1 ↦ m) (fun _ ↦ hG) (fun _ ↦ hQ) (fun _ ↦ M) (fun _ ↦ n)
    (ρ := ρ) (γ := γ) hε hδ (0 : Fin 1) 0).1
  have hMass (n : ℕ) : l n = ∫ z : Fin 1 → PAMTorus (L/ε), uvArityRetainedWhiteEntry4 (P := P) hu huRe m' hδ
    uvBareEntryRoot uvBareEntryOrder G Q' M n A' z :=
    wilsonUVEntryMeanMass_eq_unit hε hερ hδ hu huRe m G Q M n A (ρ := ρ) (γ := γ) (hF n)
  have hBound : (∑ n ∈ Finset.range (M+1), ‖l n + Q'.coeff n‖) ≤ 4 * C ^ 4 * (h + q ^ 2) := by
    simp_rw [hMass]
    exact hUnit hL' hu hκu hm' hδ hδ₁ W' hM' hB' ξ' hξ' hVer' A' hA' M hM₂ uvBareEntryRoot uvBareEntryOrder g Q'
      hQ' hg hqM hSmall hBare
  refine ⟨hBound,?_⟩
  let S := Finset.univ.filter (fun n : Fin (M+1) ↦ 0 < (n : ℕ))
  have hQ₀ : Q'.coeff 0 = 0 := hQ' 0 (by decide)
  have hSum : (∑ n : Fin (M+1), ‖Q'.coeff n‖) = ∑ n ∈ S, ‖Q'.coeff n‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have h : (i : ℕ) = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩)
    rw [h,hQ₀,norm_zero]
  have hExtra : (∑ n ∈ S, ‖l n + Q'.coeff n‖) ≤ 4 * C ^ 4 * (h + q ^ 2) := by
    calc
      _ ≤ ∑ n : Fin (M+1), ‖l n + Q'.coeff n‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ norm_nonneg _)
      _ ≤ _ := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ ‖l n + Q'.coeff n‖) (M+1)]
        exact hBound
  unfold uvTruncatedCoefficientL1
  change (∑ n ∈ Finset.range (M+1), ‖Q'.coeff n‖) ≤ _
  rw [← Fin.sum_univ_eq_sum_range (fun n ↦ ‖Q'.coeff n‖) (M+1), hSum]
  refine (Finset.sum_le_sum (g := fun n : Fin (M+1) ↦ ‖l n + Q'.coeff n‖ + ‖l n‖) (fun n _ ↦ ?_)).trans ?_
  · simpa only [add_sub_cancel_left]
      using norm_sub_le (l n + Q'.coeff n) (l n)
  · rw [Finset.sum_add_distrib]
    exact add_le_add_right hExtra _

end PAM4D
