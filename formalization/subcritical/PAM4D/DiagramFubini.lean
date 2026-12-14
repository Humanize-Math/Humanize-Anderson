import PAM4D.Noise
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian moment domination for ultraviolet paths

A spatially integrable deterministic kernel amplitude and uniform even
Gaussian moments make the joint space-noise integral absolutely integrable.
The resulting Fubini identity evaluates each spatial slice by Wick's formula.
-/

open MeasureTheory Finset
open scoped BigOperators ENNReal

namespace PAM4D

section MomentDomination

variable {I Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- A product of finitely many observations is bounded by the sum of their
    even powers plus one. No independence is needed for this estimate. -/
theorem diagram_absProduct_le_evenSum (s : Finset I) (x : I → ℝ) :
    |∏ i ∈ s, x i| ≤ 1 + ∑ i ∈ s, |x i| ^ (2 * s.card) := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun j => |x j|)
    let r := max 1 |x i|
    have hr : 1 ≤ r := le_max_left _ _
    have hprod : (∏ j ∈ s, |x j|) ≤ r ^ s.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
      intro j hj
      exact (Finset.le_sup' (fun j => |x j|) hj).trans (hmax.symm ▸ le_max_right _ _)
    calc
      |∏ j ∈ s, x j| = ∏ j ∈ s, |x j| := Finset.abs_prod _ _
      _ ≤ r ^ s.card := hprod
      _ ≤ r ^ (2 * s.card) := pow_le_pow_right₀ hr (by omega)
      _ ≤ _ := by
        by_cases hx : 1 ≤ |x i|
        · dsimp [r]
          rw [max_eq_right hx]
          exact (Finset.single_le_sum (f := fun j => |x j| ^ (2 * s.card))
            (fun j _ => pow_nonneg (abs_nonneg _) _) hi).trans (by linarith)
        · dsimp [r]
          rw [max_eq_left (le_of_not_ge hx), one_pow]
          linarith [Finset.sum_nonneg (s := s) (f := fun j => |x j| ^ (2 * s.card))
            (fun j _ => pow_nonneg (abs_nonneg _) _)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- The probability integral of the absolute product is finite and bounded
    uniformly by the common even-moment bound of its factors. -/
theorem diagramProduct_integrable_norm_bound (s : Finset I) (Y : I → Ω → ℝ) (C : ℝ)
    (hY : ∀ i ∈ s, Measurable (Y i))
    (hInt : ∀ i ∈ s, Integrable (fun ω => |Y i ω| ^ (2 * s.card)) P)
    (hMoment : ∀ i ∈ s, (∫ ω, |Y i ω| ^ (2 * s.card) ∂P) ≤ C) :
    Integrable (fun ω => ∏ i ∈ s, Y i ω) P ∧
      (∫ ω, |∏ i ∈ s, Y i ω| ∂P) ≤ 1 + (s.card : ℝ) * C := by
  have hSum : Integrable (fun ω => ∑ i ∈ s, |Y i ω| ^ (2 * s.card)) P :=
    integrable_finset_sum s hInt
  have hDom : Integrable (fun ω => 1 + ∑ i ∈ s, |Y i ω| ^ (2 * s.card)) P :=
    (integrable_const (1 : ℝ)).add hSum
  have hMeas : Measurable (fun ω => ∏ i ∈ s, Y i ω) := Finset.measurable_prod s hY
  have hIntProd : Integrable (fun ω => ∏ i ∈ s, Y i ω) P := hDom.mono' hMeas.aestronglyMeasurable
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using diagram_absProduct_le_evenSum s (fun i => Y i ω))
  refine ⟨hIntProd, ?_⟩
  have hAbs : Integrable (fun ω => |∏ i ∈ s, Y i ω|) P := by simpa only [Real.norm_eq_abs] using hIntProd.norm
  calc
    _ ≤ ∫ ω, 1 + ∑ i ∈ s, |Y i ω| ^ (2 * s.card) ∂P :=
      integral_mono hAbs hDom (fun ω => diagram_absProduct_le_evenSum s (fun i => Y i ω))
    _ = 1 + ∑ i ∈ s, ∫ ω, |Y i ω| ^ (2 * s.card) ∂P := by
      rw [integral_add (integrable_const (1 : ℝ)) hSum, integral_finset_sum s hInt]
      simp
    _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul] using
      add_le_add_left (Finset.sum_le_sum hMoment) (1 : ℝ)

/-- Genuine space-noise Fubini for any spatial path with an integrable
    deterministic amplitude. Uniform even moments suffice for absolute
    integrability on the product measure. -/
theorem diagramPath_expectation_fubini (ν : Measure Z) [SFinite ν] (s : Finset I)
    (amp : Z → ℂ) (hAmp : Measurable amp) (hAmpI : Integrable amp ν)
    (Y : I → Z → Ω → ℝ) (C : ℝ)
    (hY : ∀ i ∈ s, Measurable (Function.uncurry (Y i)))
    (hInt : ∀ z i, i ∈ s → Integrable (fun ω => |Y i z ω| ^ (2 * s.card)) P)
    (hMoment : ∀ z i, i ∈ s → (∫ ω, |Y i z ω| ^ (2 * s.card) ∂P) ≤ C) :
    Integrable (fun q : Z × Ω => amp q.1 * ((∏ i ∈ s, Y i q.1 q.2 : ℝ) : ℂ)) (ν.prod P) ∧
    (∫ ω, ∫ z, amp z * ((∏ i ∈ s, Y i z ω : ℝ) : ℂ) ∂ν ∂P) =
      ∫ z, amp z * ((∫ ω, ∏ i ∈ s, Y i z ω ∂P : ℝ) : ℂ) ∂ν := by
  let F : Z × Ω → ℂ := fun q => amp q.1 * ((∏ i ∈ s, Y i q.1 q.2 : ℝ) : ℂ)
  have hF : Measurable F := (hAmp.comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp (Finset.measurable_prod s hY))
  have hSection (z : Z) := diagramProduct_integrable_norm_bound P s (fun i => Y i z) C
    (fun i hi => (hY i hi).comp (measurable_const.prodMk measurable_id)) (hInt z) (hMoment z)
  have hFSection (z : Z) : Integrable (fun ω => F (z, ω)) P := by
    change Integrable (fun ω => amp z * ((∏ i ∈ s, Y i z ω : ℝ) : ℂ)) P
    exact ((hSection z).1.ofReal).const_mul _
  have hNormBound (z : Z) : (∫ ω, ‖F (z, ω)‖ ∂P) ≤ ‖amp z‖ * (1 + (s.card : ℝ) * C) := by
    change (∫ ω, ‖amp z * ((∏ i ∈ s, Y i z ω : ℝ) : ℂ)‖ ∂P) ≤ _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hSection z).2 (norm_nonneg _)
  have hFInt : Integrable F (ν.prod P) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨.of_forall hFSection, ?_⟩
    apply (hAmpI.norm.mul_const (1 + (s.card : ℝ) * C)).mono'
      hF.aestronglyMeasurable.norm.integral_prod_right'
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hNormBound z
  refine ⟨hFInt, ?_⟩
  calc
    _ = ∫ z, ∫ ω, amp z * ((∏ i ∈ s, Y i z ω : ℝ) : ℂ) ∂P ∂ν :=
      (integral_integral_swap hFInt).symm
    _ = _ := by simp only [integral_const_mul, integral_complex_ofReal]

end MomentDomination

section WhiteNoiseMoments

open Filter

/-- Pairing sum with constant covariance. Every selected pair has the same
    weight, and the number of partners decreases by two at each step. -/
theorem diagram_constantWick_even {I : Type*} [LinearOrder I] (v : ℝ)
    (n : ℕ) (s : Finset I) (hs : s.card = 2 * n) :
    uvRealWickSum (fun _ _ => v) s = (uvPairingCount n : ℝ) * v ^ n := by
  induction n generalizing s with
  | zero =>
    have h : s = ∅ := card_eq_zero.mp (by simpa using hs)
    simp [h, uvRealWickSum]
  | succ n ih =>
    have h : s.Nonempty := card_pos.mp (by omega)
    let i := s.min' h
    have hi : i ∈ s := min'_mem s h
    rw [uvRealWickSum, dif_pos h]
    dsimp only
    change (∑ j ∈ (s.erase i).attach, v * uvRealWickSum (fun _ _ => v) ((s.erase i).erase j.1)) = _
    have hsum : (∑ j ∈ (s.erase i).attach, v * uvRealWickSum (fun _ _ => v) ((s.erase i).erase j.1)) =
        ∑ _ ∈ (s.erase i).attach, v * ((uvPairingCount n : ℝ) * v ^ n) := by
      apply sum_congr rfl
      intro j hj
      have hCard : ((s.erase i).erase j.1).card = 2 * n := by
        rw [card_erase_of_mem j.2, card_erase_of_mem hi, hs]
        omega
      rw [ih _ hCard]
    rw [hsum, sum_const, nsmul_eq_mul, card_attach, card_erase_of_mem hi, hs]
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, uvPairingCount_succ, pow_succ]
    push_cast
    ring

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ρ : Measure X} {P : Measure Ω}

/-- Every even absolute moment of a white-noise test exists, by the
    singleton-coordinate marginal and polynomial integrability of an
    actual finite Gaussian array. -/
theorem WhiteNoiseLaw.integrable_even_abs (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) (n : ℕ) :
    Integrable (fun ω => |W.evaluate f ω| ^ (2 * n)) P := by
  obtain ⟨d, a, hLaw, _⟩ := W.finiteLaw (fun _ : Fin 1 => f)
  let g : (Fin 1 → ℝ) → ℝ := fun z => |z 0| ^ (2 * n)
  let T : (Fin d → ℝ) → Fin 1 → ℝ := fun x i => ∑ j : Fin d, a i j * x j
  let Y : Ω → Fin 1 → ℝ := fun ω _ => W.evaluate f ω
  have hEval : Measurable (fun z : Fin 1 → ℝ => z 0) := measurable_pi_apply 0
  have hAbsEval : Measurable (fun z : Fin 1 → ℝ => |z 0|) := continuous_abs.measurable.comp hEval
  have hg : Measurable g := hAbsEval.pow_const (2 * n)
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hY : Measurable Y := measurable_pi_lambda _ (fun _ => W.measurable_evaluate f)
  have hAbs (x : ℝ) : |x| ^ (2 * n) = x ^ (2 * n) := (even_two_mul n).pow_abs x
  have hArray : Integrable (g ∘ T) (uvGaussianArray (ι := Fin d)) := by
    simpa only [g, T, Function.comp_apply, hAbs, map_pow, uvGaussianLinear, map_sum,
      map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using
      uvGaussianArray_polynomial_integrable ((uvGaussianLinear (a 0)) ^ (2 * n))
  have hMap : Integrable g ((uvGaussianArray (ι := Fin d)).map T) :=
    (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).2 hArray
  have hEq : P.map Y = (uvGaussianArray (ι := Fin d)).map T := hLaw
  rw [← hEq] at hMap
  exact hMap.comp_measurable hY

/-- Exact even absolute white-noise moments. The variance factor is the
    norm square of the test in the actual white-noise Hilbert space. -/
theorem WhiteNoiseLaw.integral_even_abs (W : WhiteNoiseLaw ρ P) (f : Lp ℝ 2 ρ) (n : ℕ) :
    (∫ ω, |W.evaluate f ω| ^ (2 * n) ∂P) =
      (uvPairingCount n : ℝ) * (@inner ℝ _ _ f f) ^ n := by
  have h := W.integral_Wick (fun _ : Fin (2 * n) => f) univ
  rw [diagram_constantWick_even _ n univ (by simp)] at h
  simpa only [(even_two_mul n).pow_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

end WhiteNoiseMoments

section MollifiedPaths

open Filter

variable {Ω Z : Type*} {I : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [Fintype I] [LinearOrder I]
  {L B : ℝ} [Fact (0 < L)] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The spatially stationary variance follows by translating the Haar
    integral of the square of the mollifier. -/
theorem diagram_mollifier_variance {φ : PAMTorus L → ℝ} (hφ : Measurable φ)
    (hB : ∀ u, |φ u| ≤ B) (x : PAMTorus L) :
    @inner ℝ _ _ (mollifierNoiseTest hφ hB x) (mollifierNoiseTest hφ hB x) =
      ∫ y, φ (-y) * φ (-y) := by
  rw [mollifierNoiseTest_inner]
  calc
    _ = ∫ y, φ (-(y + (-x))) * φ (-(y + (-x))) := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        have h : x - y = -(y + (-x)) := by abel
        dsimp only
        rw [h]
    _ = _ := integral_add_right_eq_self (fun y => φ (-y) * φ (-y)) (-x)

/-- Space-noise expectation exchange for a path of the actual mollified
    Haar-torus noise. The input `ξ` is any jointly measurable version of
    the translated white-noise evaluations. The result integrates the
    `lo:detail-tree-integral` type deterministic amplitude against the
    actual mollifier covariance pairing sum. -/
theorem diagramMollified_path_Wick_fubini (ν : Measure Z) [SFinite ν]
    (W : WhiteNoiseLaw (volume : Measure (PAMTorus L)) P)
    {φ : PAMTorus L → ℝ} (hφ : Measurable φ) (hB : ∀ u, |φ u| ≤ B)
    (ξ : PAMTorus L → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hVersion : ∀ x, ξ x =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hB x))
    (z : I → Z → PAMTorus L) (hz : ∀ i, Measurable (z i)) (s : Finset I)
    (amp : Z → ℂ) (hAmp : Measurable amp) (hAmpI : Integrable amp ν) :
    Integrable (fun q : Z × Ω => amp q.1 * ((∏ i ∈ s, ξ (z i q.1) q.2 : ℝ) : ℂ)) (ν.prod P) ∧
    (∫ ω, ∫ u, amp u * ((∏ i ∈ s, ξ (z i u) ω : ℝ) : ℂ) ∂ν ∂P) =
      ∫ u, amp u * ((uvRealWickSum (fun i j => ∫ y, φ (z i u - y) * φ (z j u - y)) s : ℝ) : ℂ) ∂ν := by
  let v : ℝ := ∫ y, φ (-y) * φ (-y)
  let C := (uvPairingCount s.card : ℝ) * v ^ s.card
  let Y : I → Z → Ω → ℝ := fun i u ω => ξ (z i u) ω
  have hYm (i : I) : Measurable (Function.uncurry (Y i)) :=
    hξ.comp (((hz i).comp measurable_fst).prodMk measurable_snd)
  have hEven (u : Z) (i : I) : (fun ω => |Y i u ω| ^ (2 * s.card)) =ᵐ[P]
      fun ω => |W.evaluate (mollifierNoiseTest hφ hB (z i u)) ω| ^ (2 * s.card) :=
    (hVersion (z i u)).fun_comp (fun a : ℝ => |a| ^ (2 * s.card))
  have hInt (u : Z) (i : I) : Integrable (fun ω => |Y i u ω| ^ (2 * s.card)) P :=
    (W.integrable_even_abs (mollifierNoiseTest hφ hB (z i u)) s.card).congr (hEven u i).symm
  have hMoment (u : Z) (i : I) : (∫ ω, |Y i u ω| ^ (2 * s.card) ∂P) = C := by
    rw [integral_congr_ae (hEven u i), W.integral_even_abs, diagram_mollifier_variance]
  obtain ⟨hProduct, hFubini⟩ := diagramPath_expectation_fubini P ν s amp hAmp hAmpI Y C
    (fun i _ => hYm i) (fun u i _ => hInt u i) (fun u i _ => (hMoment u i).le)
  refine ⟨hProduct, hFubini.trans ?_⟩
  apply integral_congr_ae
  exact .of_forall fun u => by
    have hBoth : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i u ω = W.evaluate (mollifierNoiseTest hφ hB (z i u)) ω :=
      (Finset.eventually_all s).mpr (fun i _ => hVersion (z i u))
    have hEq : (fun ω => ∏ i ∈ s, Y i u ω) =ᵐ[P]
        fun ω => ∏ i ∈ s, W.evaluate (mollifierNoiseTest hφ hB (z i u)) ω :=
      hBoth.mono fun ω hω => Finset.prod_congr rfl hω
    exact congrArg (fun r : ℝ => amp u * (r : ℂ))
      ((integral_congr_ae hEq).trans (mollifiedNoise_Wick (I := I) W hφ hB (fun i => z i u) s))

end MollifiedPaths

end PAM4D
