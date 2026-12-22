import PAM4D.UVVertexDilation

/-!
# Exact change of physical scale for every retained coefficient
-/

open Function MeasureTheory Polynomial
open scoped BigOperators Classical ContinuousMap Polynomial

noncomputable section
namespace PAM4D

variable {L ε : ℝ} [Fact (0 < L)] [Fact (0 < L / ε)]
local notation "T" => PAMTorus L
local notation "U" => PAMTorus (L/ε)

def uvDilationBare (ε : ℝ) (Q : ℂ[X]) : ℂ[X] := (ε : ℂ) ^ 2 • Q

def uvDilationSample (A : C(T,ℂ)) : C(U,ℂ) := (ε : ℂ) ^ 2 • torusUVFunctionPullback L ε A

private theorem torusUVConj_scalar (a : ℂ) :
    (torusUVFunctionPullback L ε).conjRingEquiv (algebraMap ℂ (Module.End ℂ C(T,ℂ)) a) =
      algebraMap ℂ (Module.End ℂ C(U,ℂ)) a := by
  let e := torusUVFunctionPullback L ε
  ext f x
  change e (a • (e.symm f)) x = (a • f) x
  rw [map_smul, LinearEquiv.apply_symm_apply]

private theorem torusUVConj_mul (A : C(T,ℂ)) :
    (torusUVFunctionPullback L ε).conjRingEquiv (uvMultiplication A) =
      uvMultiplication (torusUVFunctionPullback L ε A) := by
  let e := torusUVFunctionPullback L ε
  ext f x
  change A (torusUVDilation L ε x) * ((e.symm f) (torusUVDilation L ε x)) = (e A) x * f x
  change (e A) x * (e (e.symm f)) x = (e A) x * f x
  rw [LinearEquiv.apply_symm_apply]

private def torusUVConjOp (L ε : ℝ) [Fact (0 < L)] [Fact (0 < L/ε)] :
    (C(PAMTorus L,ℂ) →L[ℂ] C(PAMTorus L,ℂ)) →+*
      Module.End ℂ C(PAMTorus (L/ε),ℂ) :=
  (torusUVFunctionPullback L ε).conjRingEquiv.toRingHom.comp ContinuousLinearMap.toLinearMapRingHom

private theorem uvBoundedPotential_map_uvConj (A : C(T,ℂ)) (G Q : ℂ[X]) :
    (uvBoundedPotential A G Q).map (torusUVConjOp L ε) =
      (uvBoundedPotential (torusUVFunctionPullback L ε A) G Q).map ContinuousLinearMap.toLinearMapRingHom := by
  have h : (torusUVFunctionPullback L ε).conjRingEquiv.toRingHom.comp
      (algebraMap ℂ (Module.End ℂ C(T,ℂ))) = algebraMap ℂ (Module.End ℂ C(U,ℂ)) :=
    RingHom.ext torusUVConj_scalar
  unfold torusUVConjOp
  rw [← Polynomial.map_map, uvBoundedPotential_map_toLinearMap, uvBoundedPotential_map_toLinearMap]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, h]
  congr 2
  exact congrArg C (torusUVConj_mul (L := L) (ε := ε) A)

private theorem uvBoundedPotential_scale {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (a : ℂ) (A : C(X,ℂ)) (G Q : ℂ[X]) :
    (uvBoundedPotential (a • A) G (a • Q)).map ContinuousLinearMap.toLinearMapRingHom =
      a • ((uvBoundedPotential A G Q).map ContinuousLinearMap.toLinearMapRingHom) := by
  rw [uvBoundedPotential_map_toLinearMap, uvBoundedPotential_map_toLinearMap]
  ext d f x
  simp only [coeff_add, coeff_smul, coeff_C_mul, coeff_map, coeff_neg, LinearMap.add_apply,
    LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change (a * A x) * (G.coeff d * f x) + (-(a * Q.coeff d)) * f x =
    a * (A x * (G.coeff d * f x) + (-Q.coeff d) * f x)
  ring

set_option maxHeartbeats 850000 in
theorem torusUVFunctionPullback_vertex_coefficient (hε : 0 < ε) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {s : ℝ} (hs : 0 ≤ s) (A : C(T,ℂ)) (G Q : ℂ[X]) (M n : ℕ) (f : C(T,ℂ)) :
    let m' := (ε : ℂ) ^ 2 * m
    let V := finiteVertex (M + 1) (uvBoundedPotential A G Q) (C (angledConvolutionPath4 L hu huRe m (ε^2*s)))
    let V' := finiteVertex (M + 1) (uvBoundedPotential (uvDilationSample A) G (uvDilationBare ε Q))
      (C (angledConvolutionPath4 (L/ε) hu huRe m' s))
    torusUVFunctionPullback L ε (V.coeff n f) = ((ε : ℂ)⁻¹ ^ 2) • V'.coeff n (torusUVFunctionPullback L ε f) := by
  intro m' V V'
  let e := torusUVFunctionPullback L ε
  let E := Module.End ℂ C(U,ℂ)
  let k := angledConvolutionPath4 (L/ε) hu huRe m' s
  let a := (ε:ℂ)^2
  have ha : a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε.ne')
  let W := (uvBoundedPotential (e A) G Q).map ContinuousLinearMap.toLinearMapRingHom
  have hK : torusUVConjOp L ε (angledConvolutionPath4 L hu huRe m (ε^2*s)) = a • k.toLinearMap := by
    ext f x
    change e (angledConvolutionPath4 L hu huRe m (ε^2*s) (e.symm f)) x = _
    have h := torusUVFunctionPullback_green hε hu huRe m hs (e.symm f)
    change e (angledConvolutionPath4 L hu huRe m (ε^2*s) (e.symm f)) = a • k (e (e.symm f)) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact congrArg (fun y : C(U,ℂ) ↦ y x) h
  have hC : (C (torusUVConjOp L ε (angledConvolutionPath4 L hu huRe m (ε^2*s))) : E[X]) =
      a • C k.toLinearMap := by
    rw [hK, smul_C]
  have hV : V.map (torusUVConjOp L ε) = finiteVertex (M+1) W (a • C k.toLinearMap) := by
    unfold V
    simp only [finiteVertex_eq_sum, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_mul,
      uvBoundedPotential_map_uvConj, Polynomial.map_C]
    exact Finset.sum_congr rfl (fun j _ ↦ congrArg (fun J : E[X] ↦ (W * J) ^ j * W) hC)
  have hV' : V'.map ContinuousLinearMap.toLinearMapRingHom = finiteVertex (M+1) (a • W) (C k.toLinearMap) := by
    unfold V'
    have hU : (uvBoundedPotential (uvDilationSample A) G (uvDilationBare ε Q)).map
        ContinuousLinearMap.toLinearMapRingHom = a • W := uvBoundedPotential_scale a (e A) G Q
    simp only [finiteVertex_eq_sum, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_mul, hU, Polynomial.map_C]
    rfl
  have h : V.map (torusUVConjOp L ε) = a⁻¹ • V'.map ContinuousLinearMap.toLinearMapRingHom := by
    rw [hV, hV']
    have h := finiteVertex_smul_balanced (M+1) (inv_ne_zero ha) (a • W) (C k.toLinearMap)
    rw [inv_inv, smul_smul, inv_mul_cancel₀ ha, one_smul] at h
    exact h
  have hz := congrArg (fun W : E[X] ↦ W.coeff n (e f)) h
  simp only [coeff_smul, coeff_map] at hz
  change (e.conjRingEquiv (V.coeff n).toLinearMap) (e f) = a⁻¹ • V'.coeff n (e f) at hz
  change e (V.coeff n (e.symm (e f))) = _ at hz
  rw [LinearEquiv.symm_apply_apply] at hz
  simpa only [a, inv_pow] using hz

set_option maxHeartbeats 850000 in
theorem wilsonSmoothedVertexEndpoint_uvDilation (hε : 0 < ε) {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re)
    (m : ℂ) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (A : C(T,ℂ)) (G Q : ℂ[X]) (M n : ℕ) (x y : U) :
    wilsonSmoothedVertexEndpoint (L := L) hu huRe m G Q M n (mul_pos (sq_pos_of_pos hε) hδ)
      (ε ^ 2 * s) A (torusUVDilation L ε x) (torusUVDilation L ε y) =
      (ε : ℂ)⁻¹ ^ 6 * wilsonSmoothedVertexEndpoint (L := L/ε) hu huRe ((ε : ℂ)^2*m)
        G (uvDilationBare ε Q) M n hδ s (uvDilationSample A) x y := by
  let e := torusUVFunctionPullback L ε
  let hθ : 0 < ε^2*δ := mul_pos (sq_pos_of_pos hε) hδ
  let f := uvArityRightHeatProfile4 (L := L) hθ (torusUVDilation L ε y)
  let f' := uvArityRightHeatProfile4 (L := L/ε) hδ y
  let V := finiteVertex (M+1) (uvBoundedPotential A G Q) (C (angledConvolutionPath4 L hu huRe m (ε^2*s)))
  let V' := finiteVertex (M+1) (uvBoundedPotential (uvDilationSample A) G (uvDilationBare ε Q))
    (C (angledConvolutionPath4 (L/ε) hu huRe ((ε : ℂ)^2*m) s))
  let J := uvBoundedComplexHeatConvolution L ((ε^2*δ : ℝ) : ℂ) hθ
  let J' := uvBoundedComplexHeatConvolution (L/ε) (δ : ℂ) hδ
  have hJ : e (J (V.coeff n f)) = J' (e (V.coeff n f)) := torusUVFunctionPullback_heat hε hδ (V.coeff n f)
  have hV : e (V.coeff n f) = ((ε : ℂ)⁻¹ ^ 2) • V'.coeff n (e f) :=
    torusUVFunctionPullback_vertex_coefficient hε hu huRe m hs A G Q M n f
  have hf : e f = (ε : ℂ)⁻¹ ^ 4 • f' := torusUVFunctionPullback_heatProfile hε hδ y
  change e (J (V.coeff n f)) x = _ * J' (V'.coeff n f') x
  rw [hJ,hV,hf,map_smul,map_smul,map_smul,smul_smul,← pow_add]
  rfl

end PAM4D
