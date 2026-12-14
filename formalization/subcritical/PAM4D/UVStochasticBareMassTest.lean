import PAM4D.StochasticBareMassPath
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The Bochner mass of the actual one-point UV profile is its
constant-mode test. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section

namespace PAM4D

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {L : ℝ} [Fact (0 < L)]

abbrev uvBareEntryRoot : Fin 1 × Bool := (0, false)

def uvBareEntryOrder : Fin 1 ≃ {e : Fin 1 × Bool // e ≠ uvBareEntryRoot} where
  toFun _ := ⟨(0,true), by decide⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv e := by
    apply Subtype.ext
    apply Prod.ext (Subsingleton.elim _ _)
    change true = e.1.2
    cases h : e.1.2
    · exact (e.2 (Prod.ext (Subsingleton.elim _ _) h)).elim
    · rfl

private theorem uvDegreeAllocations_fin_one (n : ℕ) {R : Type*} [AddCommMonoid R]
    (F : ℕ → R) :
    (∑ r ∈ uvDegreeAllocations (Fin 1) n, F (r 0)) = F n := by
  let a : Fin 1 → Fin (n + 1) := fun _ => ⟨n,Nat.lt_succ_self n⟩
  have ha : a ∈ uvDegreeAllocations (Fin 1) n := by
    simp [uvDegreeAllocations, a, Fin.sum_univ_one]
  rw [sum_eq_single_of_mem a ha]
  intro r hr hrne
  exfalso
  apply hrne
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  apply Fin.ext
  simpa only [uvDegreeAllocations, mem_filter, mem_univ, true_and, Fin.sum_univ_one] using hr

def uvEntryHeatOperator {δ : ℝ} (hδ : 0 < δ) :
    C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) :=
  uvBoundedConvolution volume (fun z => (compactTorusHeat4 L δ z : ℂ)) (uvArityHeat_integrable hδ)

theorem uvAritySmoothedCoefficient4_eq_tested {δ : ℝ} (hδ : 0 < δ)
    {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ) (G Q : ℂ[X]) (M n : ℕ)
    (A f : C(PAMTorus L, ℂ)) (x : PAMTorus L) :
    uvAritySmoothedCoefficient4 hδ hu huRe m G Q M n A f x =
      uvAngledTestedVertexPath L hu huRe m G Q M n (uvEntryHeatOperator hδ) f x 1 A := by
  unfold uvAritySmoothedCoefficient4 uvAngledTestedVertexPath
  dsimp only
  have hK : uvConvolution volume (angledHeatPath4 L u m 1) (angledHeatPath4_integrable L hu huRe m 1) =
      ContinuousLinearMap.toLinearMapRingHom (angledConvolutionPath4 L hu huRe m 1) := rfl
  rw [← uvBoundedPotential_map_toLinearMap, hK,
    ← map_C (f := ContinuousLinearMap.toLinearMapRingHom)]
  let e : (C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ)) →+* Module.End ℂ C(PAMTorus L, ℂ) :=
    ContinuousLinearMap.toLinearMapRingHom
  let U := uvBoundedPotential A G Q
  let K := C (angledConvolutionPath4 L hu huRe m 1)
  have hMap : (finiteVertex (M + 1) U K).map e =
      finiteVertex (M + 1) (U.map e) (K.map e) := by
    have h := map_finiteVertex (R := (C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ))[X])
      (S := (Module.End ℂ C(PAMTorus L, ℂ))[X]) (Polynomial.mapRingHom e) (M + 1) U K
    exact h
  change uvConvolution volume (fun y => (compactTorusHeat4 L δ y : ℂ)) (uvArityHeat_integrable hδ)
    ((finiteVertex (M + 1) (U.map e) (K.map e)).coeff n f) x = _
  rw [← hMap, coeff_map]
  rfl

theorem uvArityRightHeatProfile4_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (uvArityRightHeatProfile4 (L := L) hδ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Complex.continuous_ofReal.comp ((uvCompactTorusHeat4_continuous hδ).comp
    (continuous_fst.sub continuous_snd))

theorem uvArityRightHeatProfile4_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ y, uvArityRightHeatProfile4 (L := L) hδ y) = 1 := by
  have hI : Integrable (uvArityRightHeatProfile4 (L := L) hδ) :=
    (uvArityRightHeatProfile4_continuous (L := L) hδ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  ext x
  change (ContinuousMap.evalCLM ℂ x) (∫ y, uvArityRightHeatProfile4 hδ y) = 1
  rw [← (ContinuousMap.evalCLM ℂ x).integral_comp_comm hI]
  change (∫ y : PAMTorus L, (compactTorusHeat4 L δ (y - x) : ℂ)) = 1
  simp only [sub_eq_add_neg, integral_add_right_eq_self, integral_complex_ofReal, compactTorusHeat4_mass L hδ,
    Complex.ofReal_one]

private theorem uvArityRetainedWhiteEntry4_fin_one_eq {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {δ : ℝ} (hδ : 0 < δ) (G Q : ℂ[X]) (M n : ℕ) (A : Ω → C(PAMTorus L, ℂ))
    (ζ : Fin 1 → PAMTorus L) :
    uvArityRetainedWhiteEntry4 (P := P) hu huRe m hδ uvBareEntryRoot uvBareEntryOrder G Q M n A ζ =
      ∫ ω, uvAngledTestedVertexPath L hu huRe m G Q M n (uvEntryHeatOperator hδ)
        (uvArityRightHeatProfile4 hδ (ζ 0)) 0 1 (A ω) ∂P := by
  unfold uvArityRetainedWhiteEntry4
  simp [uvOrderedCumulant_fin_one, uvArityEndpointAt, uvBareEntryRoot, uvBareEntryOrder,
    uvAritySmoothedCoefficient4_eq_tested]
  exact uvDegreeAllocations_fin_one n fun r => ∫ ω,
    uvAngledTestedVertexPath L hu huRe m G Q M r (uvEntryHeatOperator hδ)
      (uvArityRightHeatProfile4 hδ (ζ 0)) 0 1 (A ω) ∂P

/-- Integrating the relative endpoint of the stochastic UV entry
evaluates the same operator coefficient on the constant function. -/
theorem uvArityRetainedWhiteEntry4_integral_eq_tested {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {δ : ℝ} (hδ : 0 < δ) (G Q : ℂ[X]) {M n : ℕ} (hn : n ≤ M)
    (A : Ω → C(PAMTorus L, ℂ)) (hA : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1 + ‖A ω‖) ^ d) P) :
    (∫ ζ : Fin 1 → PAMTorus L,
      uvArityRetainedWhiteEntry4 (P := P) hu huRe m hδ uvBareEntryRoot uvBareEntryOrder G Q M n A ζ) =
        ∫ ω, uvAngledTestedVertexPath L hu huRe m G Q M n (uvEntryHeatOperator hδ) 1 0 1 (A ω) ∂P := by
  let K := angledConvolutionPath4 L hu huRe m 1
  let V (a : C(PAMTorus L, ℂ)) := (finiteVertex (M + 1) (uvBoundedPotential a G Q) (C K)).coeff n
  let F := uvArityRightHeatProfile4 (L := L) hδ
  let J := (ContinuousMap.evalCLM ℂ (0 : PAMTorus L)).comp (uvEntryHeatOperator hδ)
  let T (f : C(PAMTorus L, ℂ)) := J.comp (ContinuousLinearMap.apply ℂ C(PAMTorus L, ℂ) f)
  obtain ⟨hV, c, hc, d, hD⟩ := uvBoundedVertexCoefficient_local_envelope (s := (0 : ℝ)) (ε := 1)
    G Q M (fun _ => K) (fun _ => K) (k := 1 + ‖K‖) (h := 1 + ‖K‖)
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _))
    (fun _ _ => le_add_of_nonneg_left zero_le_one) (fun _ _ => le_add_of_nonneg_left zero_le_one)
  have hI : Integrable (fun ω => V (A ω)) P := by
    have hSm : StronglyMeasurable (fun ω => V (A ω)) := (hV 0 n).1.comp_stronglyMeasurable hA
    have hDom : Integrable (fun ω => c * (1 + ‖A ω‖) ^ d) P := (hMom d).const_mul c
    have hAe : AEStronglyMeasurable (fun ω => V (A ω)) P := hSm.aestronglyMeasurable
    refine Integrable.mono' (f := fun ω => V (A ω)) hDom hAe ?_
    exact .of_forall fun ω => (hD 0 (Metric.mem_ball_self zero_lt_one) (A ω) n hn).1
  have hFI : Integrable F := (uvArityRightHeatProfile4_continuous hδ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  simp_rw [uvArityRetainedWhiteEntry4_fin_one_eq]
  change (∫ ζ : Fin 1 → PAMTorus L, ∫ ω, T (F (ζ 0)) (V (A ω)) ∂P) =
    ∫ ω, T 1 (V (A ω)) ∂P
  calc
    _ = ∫ y, ∫ ω, T (F y) (V (A ω)) ∂P :=
      (volume_preserving_funUnique (Fin 1) (PAMTorus L)).integral_comp' _
    _ = _ := by
      have hIntegrate (f : C(PAMTorus L, ℂ)) :
          (∫ ω, T f (V (A ω)) ∂P) = T f (∫ ω, V (A ω) ∂P) :=
        (T f).integral_comp_comm hI
      simp_rw [hIntegrate]
      let D := J.comp (∫ ω, V (A ω) ∂P)
      change (∫ y, D (F y)) = D 1
      rw [D.integral_comp_comm hFI, uvArityRightHeatProfile4_integral hδ]

end PAM4D
