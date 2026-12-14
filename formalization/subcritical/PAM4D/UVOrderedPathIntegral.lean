import PAM4D.UVWordCoefficients
import Mathlib.MeasureTheory.Constructions.Pi

open Finset MeasureTheory Polynomial
open scoped BigOperators ENNReal Polynomial ContinuousMap

noncomputable section

namespace PAM4D

section OrderedChain

variable {X : Type*} [AddCommGroup X]

/-- Root-to-first-endpoint kernel followed by the propagator edges of the
    ordered insertion chain. -/
def uvOrderedChainKernel (J K : X → ℂ) : (n : ℕ) → X → (Fin (n + 1) → X) → ℂ
  | 0, x, q => J (x - q 0)
  | n + 1, x, q => J (x - q 0) * uvOrderedChainKernel K K n (q 0) (Fin.tail q)

theorem uvOrderedChainKernel_eq_product (J K : X → ℂ) (n : ℕ) (x : X) (q : Fin (n + 1) → X) :
    uvOrderedChainKernel J K n x q = J (x - q 0) * ∏ i : Fin n, K (q i.castSucc - q i.succ) := by
  induction n generalizing J x with
  | zero => simp [uvOrderedChainKernel]
  | succ n ih =>
    rw [uvOrderedChainKernel, ih, Fin.prod_univ_succ]
    simp only [Fin.tail, Fin.castSucc_zero, Fin.succ_castSucc]

variable [TopologicalSpace X] [SecondCountableTopology X]
  [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]

theorem uvOrderedChainKernel_measurable (J K : X → ℂ) (hJ : Measurable J) (hK : Measurable K)
    (n : ℕ) : Measurable (fun z : X × (Fin (n + 1) → X) => uvOrderedChainKernel J K n z.1 z.2) := by
  induction n generalizing J with
  | zero =>
    exact hJ.comp (measurable_fst.sub ((measurable_pi_apply 0).comp measurable_snd))
  | succ n ih =>
    have h₀ : Measurable (fun z : X × (Fin (n + 1 + 1) → X) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hT : Measurable (fun z : X × (Fin (n + 1 + 1) → X) => Fin.tail z.2) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd
    exact (hJ.comp (measurable_fst.sub h₀)).mul ((ih K hK).comp (h₀.prodMk hT))

variable (μ : Measure X) [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

private def uvChainHeadEquiv (n : ℕ) :
    (Fin (n + 1 + 1) → X) ≃ᵐ X × (Fin (n + 1) → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => X) 0

omit [AddCommGroup X] [TopologicalSpace X] [SecondCountableTopology X]
  [IsTopologicalAddGroup X] [BorelSpace X] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
private theorem uvChainHeadEquiv_measPreserving (n : ℕ) :
    MeasurePreserving (uvChainHeadEquiv (X := X) n) (Measure.pi (fun _ => μ))
      (μ.prod (Measure.pi (fun _ => μ))) :=
  measurePreserving_piFinSuccAbove (fun _ => μ) 0

omit [AddCommGroup X] [TopologicalSpace X] [SecondCountableTopology X]
  [IsTopologicalAddGroup X] [BorelSpace X] in
private theorem uvChainHeadEquiv_symm (n : ℕ) (z : X × (Fin (n + 1) → X)) :
    (uvChainHeadEquiv n).symm z = Fin.cons z.1 z.2 := by
  simp [uvChainHeadEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]

/-- The absolute mass of the product of the chain kernels is exactly the
    product of their Haar `L¹` masses. -/
theorem uvOrderedChainKernel_integrable_mass (J K : X → ℂ) (hJ : Measurable J) (hK : Measurable K)
    (hJI : Integrable J μ) (hKI : Integrable K μ) (n : ℕ) (x : X) :
    Integrable (uvOrderedChainKernel J K n x) (Measure.pi (fun _ => μ)) ∧
      (∫ q, ‖uvOrderedChainKernel J K n x q‖ ∂Measure.pi (fun _ => μ)) =
        (∫ y, ‖J y‖ ∂μ) * (∫ y, ‖K y‖ ∂μ) ^ n := by
  induction n generalizing J x with
  | zero =>
    let e := MeasurableEquiv.funUnique (Fin 1) X
    have hE : MeasurePreserving e.symm μ (Measure.pi fun _ => μ) :=
      (measurePreserving_funUnique μ (Fin 1)).symm
    have hE₀ (y : X) : uvOrderedChainKernel J K 0 x (e.symm y) = J (x - y) := rfl
    refine ⟨(hE.integrable_comp_emb e.symm.measurableEmbedding).mp ?_, ?_⟩
    · simpa only [Function.comp_apply, hE₀] using hJI.comp_sub_left x
    · rw [← hE.integral_comp' (fun q => ‖uvOrderedChainKernel J K 0 x q‖)]
      simp only [hE₀, pow_zero, mul_one]
      exact integral_sub_left_eq_self (fun y => ‖J y‖) μ x
  | succ n ih =>
    let ν : Measure (Fin (n + 1) → X) := Measure.pi fun _ => μ
    let e := uvChainHeadEquiv (X := X) n
    have hMP : MeasurePreserving e.symm (μ.prod ν) (Measure.pi fun _ => μ) :=
      (uvChainHeadEquiv_measPreserving μ n).symm
    let G (q : X × (Fin (n + 1) → X)) := uvOrderedChainKernel J K (n + 1) x (e.symm q)
    have hEq (q : X × (Fin (n + 1) → X)) : G q =
        J (x - q.1) * uvOrderedChainKernel K K n q.1 q.2 := by
      simp only [G, e, uvChainHeadEquiv_symm, uvOrderedChainKernel, Fin.cons_zero, Fin.tail_cons]
    have hM : Measurable G := (uvOrderedChainKernel_measurable J K hJ hK (n + 1)).comp
      (measurable_const.prodMk e.symm.measurable)
    have hSection (y : X) := ih K hK hKI y
    have hSlice (y : X) : (∫ v, ‖G (y,v)‖ ∂ν) = ‖J (x-y)‖ * (∫ v, ‖K v‖ ∂μ) ^ (n + 1) := by
      simp_rw [hEq, norm_mul]
      rw [integral_const_mul]
      change ‖J (x - y)‖ * (∫ v, ‖uvOrderedChainKernel K K n y v‖ ∂Measure.pi (fun _ => μ)) = _
      rw [(hSection y).2, pow_succ']
    have hGI : Integrable G (μ.prod ν) := by
      apply (integrable_prod_iff hM.aestronglyMeasurable).2
      refine ⟨.of_forall fun y => ?_, ?_⟩
      · simp_rw [hEq]
        exact (hSection y).1.const_mul _
      · simp_rw [hSlice]
        exact (hJI.comp_sub_left x).norm.mul_const _
    refine ⟨(hMP.integrable_comp_emb e.symm.measurableEmbedding).mp hGI, ?_⟩
    rw [← hMP.integral_comp' (fun q => ‖uvOrderedChainKernel J K (n + 1) x q‖)]
    change (∫ q, ‖G q‖ ∂μ.prod ν) = _
    rw [integral_prod _ hGI.norm]
    simp_rw [hSlice]
    rw [integral_mul_const, integral_sub_left_eq_self (fun y => ‖J y‖) μ x]

/-- The spatial integrand of a fixed word, with the bare operator replaced
    by multiplication by one. Its scalar coefficient is treated separately. -/
def uvOrderedWordAmplitude (J K : X → ℂ) (A f : C(X, ℂ)) (n : ℕ) (w : Fin (n + 1) → Bool)
    (x : X) (q : Fin (n + 1) → X) : ℂ :=
  uvOrderedChainKernel J K n x q * (∏ i, if w i then 1 else A (q i)) * f (q (Fin.last n))

omit [SecondCountableTopology X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] in
theorem uvOrderedWordAmplitude_eq_gaussianPositions (J K : X → ℂ) (A f : C(X, ℂ))
    (n : ℕ) (w : Fin (n + 1) → Bool) (x : X) (q : Fin (n + 1) → X) :
    uvOrderedWordAmplitude J K A f n w x q =
      (J (x - q 0) * ∏ i : Fin n, K (q i.castSucc - q i.succ)) *
        (∏ i ∈ uvGaussianPositions w, A (q i)) * f (q (Fin.last n)) := by
  have hProd : (∏ i, if w i then (1 : ℂ) else A (q i)) = ∏ i ∈ uvGaussianPositions w, A (q i) := by
    rw [uvGaussianPositions, Finset.prod_filter]
    exact prod_congr rfl fun i _ => by cases h : w i <;> simp [h]
  rw [uvOrderedWordAmplitude, uvOrderedChainKernel_eq_product, hProd]

variable [CompactSpace X]

theorem uvOrderedWordAmplitude_integrable (J K : X → ℂ) (hJ : Measurable J) (hK : Measurable K)
    (hJI : Integrable J μ) (hKI : Integrable K μ) (A f : C(X, ℂ)) (n : ℕ) (w : Fin (n + 1) → Bool)
    (x : X) : Integrable (uvOrderedWordAmplitude J K A f n w x) (Measure.pi (fun _ => μ)) := by
  let ν : Measure (Fin (n + 1) → X) := Measure.pi fun _ => μ
  let U (q : Fin (n + 1) → X) := uvOrderedChainKernel J K n x q
  let V (q : Fin (n + 1) → X) (i : Fin (n + 1)) := if w i then (1 : ℂ) else A (q i)
  let S := 1 + ‖A‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hU : Measurable U := (uvOrderedChainKernel_measurable J K hJ hK n).comp
    (measurable_const.prodMk measurable_id)
  have hV (i : Fin (n + 1)) : Measurable (fun q => V q i) := by
    cases h : w i
    · simpa only [V, h, Bool.false_eq_true, if_false] using A.continuous.measurable.comp (measurable_pi_apply i)
    · simpa only [V, h, if_true] using (measurable_const : Measurable (fun _ : Fin (n + 1) → X => (1 : ℂ)))
  have hF : Measurable (uvOrderedWordAmplitude J K A f n w x) :=
    (hU.mul (Finset.measurable_prod _ fun i _ => hV i)).mul
      (f.continuous.measurable.comp (measurable_pi_apply (Fin.last n)))
  have hUI : Integrable U ν := (uvOrderedChainKernel_integrable_mass μ J K hJ hK hJI hKI n x).1
  refine (hUI.norm.mul_const (S ^ (n + 1) * ‖f‖)).mono' hF.aestronglyMeasurable (.of_forall fun q => ?_)
  have hPot (i : Fin (n + 1)) : ‖V q i‖ ≤ S := by
    cases h : w i
    · simpa only [V, h, Bool.false_eq_true, if_false] using
        (A.norm_coe_le_norm (q i)).trans (le_add_of_nonneg_left zero_le_one)
    · simpa only [V, h, if_true, norm_one] using (le_add_of_nonneg_right (norm_nonneg A))
  have hProd : (∏ i, ‖V q i‖) ≤ S ^ (n + 1) := by
    refine (prod_le_prod (fun i (_ : i ∈ univ) => norm_nonneg (V q i)) (fun i _ => hPot i)).trans_eq ?_
    simp
  change ‖U q * (∏ i, V q i) * f (q (Fin.last n))‖ ≤ ‖U q‖ * (S ^ (n + 1) * ‖f‖)
  rw [norm_mul, norm_mul, norm_prod, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hProd (norm_nonneg _)) (f.norm_coe_le_norm _) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hS _))

omit [SecondCountableTopology X] [CompactSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X] in
private theorem uvOrderedWordAmplitude_cons (J K : X → ℂ) (A f : C(X, ℂ))
    (n : ℕ) (w : Fin (n + 1 + 1) → Bool) (x y : X) (q : Fin (n + 1) → X) :
    uvOrderedWordAmplitude J K A f (n + 1) w x (Fin.cons y q) =
      (J (x - y) * (if w 0 then 1 else A y)) * uvOrderedWordAmplitude K K A f n (Fin.tail w) y q := by
  have hLast : (Fin.last n).succ = Fin.last (n + 1) := rfl
  unfold uvOrderedWordAmplitude
  rw [uvOrderedChainKernel, Fin.prod_univ_succ, ← hLast]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, Fin.tail]
  ring

/-- Exact conversion of a nested convolution word to the actual Haar
    product integral over its ordered insertion positions. -/
theorem uvSmoothedWord_eq_orderedIntegral (J K : X → ℂ) (hJ : Measurable J) (hK : Measurable K)
    (hJI : Integrable J μ) (hKI : Integrable K μ) (A f : C(X, ℂ)) (n : ℕ) (w : Fin (n + 1) → Bool)
    (x : X) : uvConvolution μ J hJI (uvPathProfile μ K hKI A 1 f n w) x =
      ∫ q, uvOrderedWordAmplitude J K A f n w x q ∂Measure.pi (fun _ => μ) := by
  induction n generalizing J x with
  | zero =>
    let e := MeasurableEquiv.funUnique (Fin 1) X
    have hMP : MeasurePreserving e.symm μ (Measure.pi fun _ => μ) :=
      (measurePreserving_funUnique μ (Fin 1)).symm
    rw [← hMP.integral_comp' (uvOrderedWordAmplitude J K A f 0 w x), uvConvolution_kernel_form]
    apply integral_congr_ae
    exact .of_forall fun y => by
      have hProd : (∏ i : Fin (0 + 1), if w i then (1 : ℂ) else A (e.symm y i)) =
          if w 0 then 1 else A (e.symm y 0) := Fin.prod_univ_one _
      unfold uvOrderedWordAmplitude
      dsimp only
      rw [hProd, uvOrderedChainKernel, uvPathProfile]
      cases h : w 0 <;> simp only [h, Bool.false_eq_true, if_false, if_true, ContinuousMap.mul_apply,
        ContinuousMap.one_apply, mul_assoc] <;> rfl
  | succ n ih =>
    let ν : Measure (Fin (n + 1) → X) := Measure.pi fun _ => μ
    let e := uvChainHeadEquiv (X := X) n
    have hMP : MeasurePreserving e.symm (μ.prod ν) (Measure.pi fun _ => μ) :=
      (uvChainHeadEquiv_measPreserving μ n).symm
    let F := uvOrderedWordAmplitude J K A f (n + 1) w x
    have hFI : Integrable F (Measure.pi fun _ => μ) :=
      uvOrderedWordAmplitude_integrable μ J K hJ hK hJI hKI A f (n + 1) w x
    have hProdI : Integrable (fun q => F (e.symm q)) (μ.prod ν) :=
      (hMP.integrable_comp_emb e.symm.measurableEmbedding).mpr hFI
    change uvConvolution μ J hJI (uvPathProfile μ K hKI A 1 f (n + 1) w) x = ∫ q, F q ∂Measure.pi (fun _ => μ)
    rw [← hMP.integral_comp' F, integral_prod _ hProdI, uvConvolution_kernel_form]
    apply integral_congr_ae
    exact .of_forall fun y => by
      change J (x-y) * ((if w 0 then (1 : C(X, ℂ)) else A) y *
        uvConvolution μ K hKI (uvPathProfile μ K hKI A 1 f n (Fin.tail w)) y) =
          ∫ q, F (e.symm (y, q)) ∂ν
      rw [ih K hK hKI (Fin.tail w) y]
      simp_rw [F, e, uvChainHeadEquiv_symm, uvOrderedWordAmplitude_cons, integral_const_mul]
      cases h : w 0 <;> simp only [h, Bool.false_eq_true, if_false, if_true, ContinuousMap.one_apply, mul_assoc] <;> rfl

/-- Each retained coefficient of the actual smoothed finite vertex is its
    scalar word coefficient times the integral of the physical ordered word. -/
theorem uvSmoothedVertex_coeff_orderedIntegral (K J : X → ℂ) (hK : Measurable K) (hJ : Measurable J)
    (hKI : Integrable K μ) (hJI : Integrable J μ) (A f : C(X, ℂ)) {G Q : ℂ[X]}
    (hG : VanishesBelow 1 G) (hQ : VanishesBelow 2 Q) (n M : ℕ) (x : X) :
    uvConvolution μ J hJI ((finiteVertex (M + 1)
      (C (uvMultiplication A) * G.map (algebraMap ℂ (Module.End ℂ C(X, ℂ))) +
        (-Q).map (algebraMap ℂ (Module.End ℂ C(X, ℂ))))
      (C (uvConvolution μ K hKI))).coeff n f) x =
      ∑ j ∈ range (M + 1), ∑ w : Fin (j + 1) → Bool,
        if (uvGaussianPositions w).card + 2 * uvBareVertexCount j w ≤ n then
          (G ^ (uvGaussianPositions w).card * (-Q) ^ uvBareVertexCount j w).coeff n *
            ∫ q, uvOrderedWordAmplitude J K A f j w x q ∂Measure.pi (fun _ => μ)
        else 0 := by
  rw [uvSmoothedVertex_polynomial_coeff μ K J hKI hJI A f hG hQ n M x]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro w _
  split
  · exact congrArg (fun r : ℂ => _ * r) (uvSmoothedWord_eq_orderedIntegral μ J K hJ hK hJI hKI A f j w x)
  · rfl

end OrderedChain

end PAM4D
