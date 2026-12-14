import PAM4D.DiagramFubini
import PAM4D.PhysicalVertexMoments
import PAM4D.UVOrderedPathIntegral

/-!
# Translation invariance of the actual terminal one-slot expectation

The constant right input leaves only chain differences. Wick contraction
is invariant under translation of the head and every integration variable.
-/

open Filter Function MeasureTheory Finset Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem torusProductVolume_isNegInvariant : (volume : Measure T).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ : Fin 4 ↦ (volume : Measure (AddCircle L)))
    (fun _ ↦ Measure.measurePreserving_neg (volume : Measure (AddCircle L)))).map_eq

local instance : (volume : Measure T).IsNegInvariant := torusProductVolume_isNegInvariant

private theorem mollifierCovariance_translate {φ : T → ℝ} (a b x : T) :
    (∫ y, φ (x + a - y) * φ (x + b - y)) = ∫ y, φ (a - y) * φ (b - y) := by
  let F (y : T) := φ (x + a - y) * φ (x + b - y)
  have h : MeasurePreserving (MeasurableEquiv.addLeft x) (volume : Measure T) volume :=
    measurePreserving_add_left volume x
  rw [show (∫ y, φ (x + a - y) * φ (x + b - y)) = ∫ y, F y from rfl, ← h.integral_comp' F]
  simp only [F, MeasurableEquiv.coe_addLeft, add_sub_add_left_eq_sub]

theorem diagramMollified_path_mean_translate {Z : Type*} {I : Type} [MeasurableSpace Z] [Fintype I] [LinearOrder I]
    (ν : Measure Z) [SFinite ν] (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (z : I → Z → T) (hz : ∀ i, Measurable (z i)) (S : Finset I)
    (a : Z → ℂ) (ha : Measurable a) (haI : Integrable a ν) (x : T) :
    (∫ ω, ∫ q, a q * ((∏ i ∈ S, ξ (x + z i q) ω : ℝ) : ℂ) ∂ν ∂P) =
      ∫ ω, ∫ q, a q * ((∏ i ∈ S, ξ (z i q) ω : ℝ) : ℂ) ∂ν ∂P := by
  have hLeft := (diagramMollified_path_Wick_fubini (I := I) ν W hφ hM ξ hξ hV (fun i q ↦ x + z i q)
    (fun i ↦ measurable_const.add (hz i)) S a ha haI).2
  have hRight := (diagramMollified_path_Wick_fubini ν W hφ hM ξ hξ hV z hz S a ha haI).2
  refine hLeft.trans ((integral_congr_ae (.of_forall fun q ↦ ?_)).trans hRight.symm)
  simp only [mollifierCovariance_translate]

private theorem uvPathProfile_const_head_eq_integral (K : T → ℂ) (hK : Measurable K) (hi : Integrable K)
    (A : C(T, ℂ)) (x : T) (n : ℕ) (w : Fin (n + 1 + 1) → Bool) :
    uvPathProfile volume K hi A 1 1 (n + 1) w x =
      ∫ q : Fin (n + 1) → T, uvOrderedChainKernel K K n 0 q *
        ∏ i ∈ uvGaussianPositions w, A (x + Fin.cons (α := fun _ ↦ T) 0 q i) := by
  rw [uvPathProfile, ContinuousMap.mul_apply, uvSmoothedWord_eq_orderedIntegral volume K K hK hK hi hi,
    ← volume_pi, ← integral_const_mul]
  let e := MeasurableEquiv.addLeft (fun _ : Fin (n + 1) ↦ x)
  have he : MeasurePreserving e := volume_preserving_pi (fun _ ↦ measurePreserving_add_left (volume : Measure T) x)
  rw [← he.integral_comp']
  apply integral_congr_ae
  refine .of_forall fun q ↦ ?_
  change ((if w 0 then (1 : C(T, ℂ)) else A) x) *
      uvOrderedWordAmplitude K K A 1 n (Fin.tail w) x (fun j ↦ x + q j) =
    uvOrderedChainKernel K K n 0 q * ∏ i ∈ uvGaussianPositions w, A (x + Fin.cons (α := fun _ ↦ T) 0 q i)
  have hChain : uvOrderedChainKernel K K n x (fun j ↦ x + q j) = uvOrderedChainKernel K K n 0 q := by
    rw [uvOrderedChainKernel_eq_product, uvOrderedChainKernel_eq_product]
    have hHead : x - (x + q 0) = 0 - q 0 := by abel
    simp only [hHead, add_sub_add_left_eq_sub]
  have hProd : (∏ i ∈ uvGaussianPositions w, A (x + Fin.cons (α := fun _ ↦ T) 0 q i)) =
      (∏ i : Fin (n + 1 + 1), if w i then 1 else A (x + Fin.cons (α := fun _ ↦ T) 0 q i)) := by
    rw [uvGaussianPositions, Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ ↦ by cases hwi : w i <;> simp [hwi]
  rw [hProd, Fin.prod_univ_succ, uvOrderedWordAmplitude, hChain]
  simp only [Fin.cons_zero, Fin.cons_succ, add_zero, ContinuousMap.one_apply, mul_one, Fin.tail]
  cases h0 : w 0 <;> simp only [h0, Bool.false_eq_true, if_false, if_true, ContinuousMap.one_apply] <;> ring

/-- Anchor the actual path at its left endpoint with constant right input.
Its expected value is independent of the anchor point. -/
theorem uvPathProfile_whiteMean_stationary (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (n : ℕ) (w : Fin (n + 1) → Bool) (x : T) :
    (∫ ω, uvPathProfile volume K hi (A ω) 1 1 n w x ∂P) =
      ∫ ω, uvPathProfile volume K hi (A ω) 1 1 n w 0 ∂P := by
  cases n with
  | zero =>
    simp only [uvPathProfile, ContinuousMap.mul_apply, ContinuousMap.one_apply, mul_one]
    cases h : w 0
    · simp only [h, Bool.false_eq_true, if_false]
      have hMean (y : T) : (∫ ω, A ω y ∂P) = 0 := by
        have he : (fun ω ↦ A ω y) =ᵐ[P] fun ω ↦ (W.evaluate (mollifierNoiseTest hφ hM y) ω : ℂ) := by
          filter_upwards [hA, hV y] with ω hω hξω
          rw [hω y, hξω]
        have hW := W.integral_Wick (fun _ : Fin 1 ↦ mollifierNoiseTest hφ hM y) {0}
        simp only [Finset.prod_singleton] at hW
        rw [integral_congr_ae he, integral_complex_ofReal, hW]
        simp [uvRealWickSum]
      rw [hMean, hMean]
    · simp only [h, if_true, ContinuousMap.one_apply]
  | succ n =>
    let I := Fin (n + 1 + 1)
    let Z := Fin (n + 1) → T
    let z (i : I) (q : Z) := Fin.cons (α := fun _ ↦ T) 0 q i
    let a (q : Z) := uvOrderedChainKernel K K n 0 q
    have hz (i : I) : Measurable (z i) := by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact measurable_const
      · exact measurable_pi_apply j
    have ha : Measurable a := (uvOrderedChainKernel_measurable K K hK hK n).comp (measurable_const.prodMk measurable_id)
    have hai : Integrable a := by
      rw [volume_pi]
      exact (uvOrderedChainKernel_integrable_mass volume K K hK hK hi hi n 0).1
    have hTest (y : T) : (fun ω ↦ uvPathProfile volume K hi (A ω) 1 1 (n + 1) w y) =ᵐ[P]
        fun ω ↦ ∫ q : Z, a q * ((∏ i ∈ uvGaussianPositions w, ξ (y + z i q) ω : ℝ) : ℂ) := by
      filter_upwards [hA] with ω hω
      rw [uvPathProfile_const_head_eq_integral K hK hi]
      apply integral_congr_ae
      exact .of_forall fun q ↦ by simp only [a, z, Complex.ofReal_prod, hω]
    rw [integral_congr_ae (hTest x), integral_congr_ae (hTest 0)]
    simpa only [zero_add] using diagramMollified_path_mean_translate volume W hφ hM ξ hξ hV z hz
      (uvGaussianPositions w) a ha hai x

private theorem uvPathProfile_terminal_continuous (K : T → ℂ) (hi : Integrable K)
    (n : ℕ) (w : Fin (n + 1) → Bool) :
    Continuous (fun A : C(T, ℂ) ↦ uvPathProfile volume K hi A 1 1 n w) := by
  induction n with
  | zero =>
    simp only [uvPathProfile, mul_one]
    cases hw : w 0
    · simpa only [hw, Bool.false_eq_true, if_false] using (continuous_id : Continuous (id : C(T, ℂ) → C(T, ℂ)))
    · simpa only [hw, if_true] using (continuous_const : Continuous (fun _ : C(T, ℂ) ↦ (1 : C(T, ℂ))))
  | succ n ih =>
    have hc := (uvBoundedConvolution volume K hi).continuous.comp (ih (Fin.tail w))
    simp only [uvPathProfile]
    cases hw : w 0
    · simpa only [hw, Bool.false_eq_true, if_false] using continuous_id.mul hc
    · simpa only [hw, if_true, one_mul] using hc

/-- Matrix coefficient word expansion before exterior Fourier or heat tests. -/
theorem uvTerminalVertex_constant_word (K : T → ℂ) (hi : Integrable K)
    (A : C(T, ℂ)) (G Q : ℂ[X]) (N d : ℕ) (x : T) :
    ((finiteVertex (N + 1) (uvBoundedPotential A G Q) (C (uvBoundedConvolution volume K hi))).coeff d
      (1 : C(T, ℂ))) x =
      ∑ n ∈ range (N + 1), ∑ w : Fin (n + 1) → Bool,
        (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount n w).coeff d *
          uvPathProfile volume K hi A 1 1 n w x := by
  let R := Module.End ℂ C(T, ℂ)
  let e : (C(T, ℂ) →L[ℂ] C(T, ℂ)) →+* R := ContinuousLinearMap.toLinearMapRingHom
  have hMap (p q : (C(T, ℂ) →L[ℂ] C(T, ℂ))[X]) :
      (finiteVertex (N + 1) p q).map e = finiteVertex (N + 1) (p.map e) (q.map e) := by
    simp only [finiteVertex_eq_sum, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow]
  let F := finiteVertex (N + 1) (uvBoundedPotential A G Q) (C (uvBoundedConvolution volume K hi))
  change ((e (F.coeff d)) 1) x = _
  have hK : e (uvBoundedConvolution volume K hi) = uvConvolution volume K hi := rfl
  have hId : uvMultiplication (1 : C(T, ℂ)) = (1 : R) := by ext f y; simp [uvMultiplication]
  rw [← coeff_map]
  dsimp only [F]
  rw [hMap, Polynomial.map_C, hK, show e = ContinuousLinearMap.toLinearMapRingHom from rfl,
    uvBoundedPotential_map_toLinearMap, ← one_mul ((-Q).map (algebraMap ℂ R)), ← C_1, ← hId,
    uvFiniteVertex_polynomial_coeff]
  dsimp only [R]
  simp only [LinearMap.sum_apply, ContinuousMap.sum_apply, LinearMap.smul_apply, ContinuousMap.smul_apply,
    smul_eq_mul, uvPotentialWord_apply_path]

/-- Integrating the left endpoint gives the ordered amplitude with unit
exterior tests. In particular every noise insertion is a distinct factor
to which the constant-mode derivative can be applied. -/
theorem uvTerminalVertex_integrated_word (K : T → ℂ) (hK : Measurable K) (hi : Integrable K)
    (A : C(T, ℂ)) (G Q : ℂ[X]) (N d : ℕ) :
    (∫ x, ((finiteVertex (N + 1) (uvBoundedPotential A G Q) (C (uvBoundedConvolution volume K hi))).coeff d
      (1 : C(T, ℂ))) x) =
      ∑ n ∈ range (N + 1), ∑ w : Fin (n + 1) → Bool,
        (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount n w).coeff d *
          ∫ q : Fin (n + 1) → T, uvOrderedChainKernel (fun _ ↦ 1) K n 0 q *
            ∏ i ∈ uvGaussianPositions w, A (q i) := by
  let c (n : ℕ) (w : Fin (n + 1) → Bool) :=
    (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount n w).coeff d
  let H : T → ℂ := fun _ ↦ 1
  have hHI : Integrable H := integrable_const _
  have hI (n : ℕ) (w : Fin (n + 1) → Bool) :
      Integrable (fun x ↦ c n w * uvPathProfile volume K hi A 1 1 n w x) :=
    ((uvPathProfile volume K hi A 1 1 n w).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  simp_rw [uvTerminalVertex_constant_word K hi]
  change (∫ x, ∑ n ∈ range (N + 1), ∑ w : Fin (n + 1) → Bool,
    c n w * uvPathProfile volume K hi A 1 1 n w x) = _
  rw [integral_finset_sum _ (fun n _ ↦ integrable_finset_sum _ (fun w _ ↦ hI n w))]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_finset_sum _ (fun w _ ↦ hI n w)]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul]
  have h := uvSmoothedWord_eq_orderedIntegral volume H K measurable_const hK hHI hi A 1 n w 0
  rw [uvConvolution_kernel_form, ← volume_pi] at h
  simp only [H, one_mul, uvOrderedWordAmplitude_eq_gaussianPositions, ContinuousMap.one_apply, mul_one,
    ← uvOrderedChainKernel_eq_product] at h
  simp only [uvOrderedChainKernel_eq_product, one_mul]
  exact congrArg (c n w * ·) h

/-- Pointwise terminal mean of each actual finite coefficient is constant.
It therefore agrees with the evaluation used by the bare recursion. -/
theorem uvTerminalVertex_whiteMean_stationary (W : WhiteNoiseLaw (volume : Measure T) P)
    {φ : T → ℝ} {M : ℝ} (hφ : Measurable φ) (hM : ∀ a, |φ a| ≤ M)
    (ξ : T → Ω → ℝ) (hξ : Measurable (Function.uncurry ξ))
    (hV : ∀ a, ξ a =ᵐ[P] W.evaluate (mollifierNoiseTest hφ hM a))
    (A : Ω → C(T, ℂ)) (hA : ∀ᵐ ω ∂P, ∀ y, A ω y = (ξ y ω : ℂ))
    (hAm : StronglyMeasurable A) (hMom : ∀ n : ℕ, Integrable (fun ω ↦ (1 + ‖A ω‖) ^ n) P)
    (K : T → ℂ) (hK : Measurable K) (hi : Integrable K) (G Q : ℂ[X]) (N d : ℕ) (x : T) :
    let F (ω : Ω) := (finiteVertex (N + 1) (uvBoundedPotential (A ω) G Q) (C (uvBoundedConvolution volume K hi))).coeff d
    (∫ ω, F ω (1 : C(T, ℂ)) x ∂P) = ∫ ω, F ω (1 : C(T, ℂ)) 0 ∂P := by
  intro F
  have hInt (n : ℕ) (w : Fin (n + 1) → Bool) (y : T) :
      Integrable (fun ω ↦ uvPathProfile volume K hi (A ω) 1 1 n w y) P := by
    let c := (∫ z, ‖K z‖) ^ n
    have hMeas := ((ContinuousMap.evalCLM ℂ y).continuous.comp (uvPathProfile_terminal_continuous K hi n w))
      |>.comp_stronglyMeasurable hAm
    refine ((hMom (n + 1)).mul_const c).mono' hMeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have h := uvPathProfile_norm_le volume K hi (A ω) (1 : C(T, ℂ)) (1 : C(T, ℂ))
      (le_add_of_nonneg_left zero_le_one) (by simp) n w
    simpa only [c, norm_one, mul_one] using (ContinuousMap.norm_coe_le_norm _ y).trans h
  have hI (y : T) (n : ℕ) (w : Fin (n + 1) → Bool) :
      Integrable (fun ω ↦ (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount n w).coeff d *
        uvPathProfile volume K hi (A ω) 1 1 n w y) P := (hInt n w y).const_mul _
  dsimp only [F]
  simp_rw [uvTerminalVertex_constant_word K hi]
  rw [integral_finset_sum _ (fun n _ ↦ integrable_finset_sum _ (fun w _ ↦ hI x n w)),
    integral_finset_sum _ (fun n _ ↦ integrable_finset_sum _ (fun w _ ↦ hI 0 n w))]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_finset_sum _ (fun w _ ↦ hI x n w), integral_finset_sum _ (fun w _ ↦ hI 0 n w)]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul, integral_const_mul, uvPathProfile_whiteMean_stationary W hφ hM ξ hξ hV A hA K hK hi]

end PAM4D
