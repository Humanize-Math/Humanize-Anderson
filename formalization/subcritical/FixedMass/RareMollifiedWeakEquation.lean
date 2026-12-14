import FixedMass.RareKatoWeak
import Mathlib.Analysis.Convolution

/-! Differentiating a compact smooth mollifier commutes with the weak
negative Laplacian on the exact centered Euclidean test domain. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff Convolution Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 550000
set_option maxRecDepth 3000

def rareMollify (φ u : Coordinates 4 → ℝ) (x : Coordinates 4) : ℝ :=
  ∫ y,u y*φ (x-y)

theorem rareMollify_eq_convolution (φ u : Coordinates 4 → ℝ) :
    rareMollify φ u = u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ := by
  funext x
  rw [rareMollify,convolution_lsmul]
  rfl

theorem continuousDiff_rareMollify {φ u : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : LocallyIntegrable u volume) : ContDiff ℝ ∞ (rareMollify φ u) := by
  rw [rareMollify_eq_convolution]
  exact hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hφ

theorem integral_rareMollify_integrable {φ u : Coordinates 4 → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hu : LocallyIntegrable u volume)
    (x : Coordinates 4) :
    Integrable (fun y => u y*φ (x-y)) :=
  hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hu hφ x

theorem rareDirectionalDerivative_rareMollify {φ u : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : LocallyIntegrable u volume) (d : Coordinates 4) :
    rareDirectionalDerivative d (rareMollify φ u) =
      rareMollify (rareDirectionalDerivative d φ) u := by
  funext x
  rw [rareDirectionalDerivative,rareMollify_eq_convolution,rareMollify_eq_convolution]
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hu
    (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) x
  rw [h.fderiv,convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hu
    (hc.fderiv ℝ) (hφ.continuous_fderiv (by simp)) x d]
  rfl

theorem rareStrongNegLaplacian_rareMollify {φ u : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hu : LocallyIntegrable u volume) :
    rareStrongNegLaplacian (rareMollify φ u) = rareMollify (rareStrongNegLaplacian φ) u := by
  let e (i : Fin 4) : Coordinates 4 := Pi.single i 1
  let D₂ (i : Fin 4) := rareDirectionalDerivative (e i) (rareDirectionalDerivative (e i) φ)
  have h₂ (i : Fin 4) : rareDirectionalDerivative (e i)
      (rareDirectionalDerivative (e i) (rareMollify φ u)) = rareMollify (D₂ i) u := by
    rw [rareDirectionalDerivative_rareMollify hφ hc hu,
      rareDirectionalDerivative_rareMollify (rareDirectionalDerivative_contDiff hφ (e i))
        (hc.fderiv_apply (𝕜 := ℝ) (e i)) hu]
  funext x
  change -(∑ i : Fin 4, rareDirectionalDerivative (e i)
    (rareDirectionalDerivative (e i) (rareMollify φ u)) x) = _
  simp_rw [h₂,rareMollify,rareStrongNegLaplacian,mul_neg,Finset.mul_sum,integral_neg]
  congr 1
  change (∑ i : Fin 4, ∫ y,u y*D₂ i (x-y)) = ∫ y,∑ i : Fin 4, u y*D₂ i (x-y)
  rw [integral_finset_sum _ (fun i _ => integral_rareMollify_integrable
    (rareDirectionalDerivative_contDiff (rareDirectionalDerivative_contDiff hφ _) _).continuous
    ((hc.fderiv_apply (𝕜 := ℝ) (e i)).fderiv_apply (𝕜 := ℝ) (e i)) hu x)]

theorem rareDirectionalDerivative_reflect {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (d x : Coordinates 4) :
    rareDirectionalDerivative d (fun y => φ (x-y)) =
      fun y => -rareDirectionalDerivative d φ (x-y) := by
  funext y
  have hShift := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
  have h := ((hφ.differentiable (by simp) (x-y)).hasFDerivAt.comp y hShift)
  change fderiv ℝ (φ ∘ fun z => x-z) y d = _
  rw [h.fderiv]
  simp [rareDirectionalDerivative]

theorem rareStrongNegLaplacian_reflect {φ : Coordinates 4 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Coordinates 4) :
    rareStrongNegLaplacian (fun y => φ (x-y)) = fun y => rareStrongNegLaplacian φ (x-y) := by
  have h₂ (d : Coordinates 4) : rareDirectionalDerivative d
      (rareDirectionalDerivative d (fun y => φ (x-y))) =
        fun y => rareDirectionalDerivative d (rareDirectionalDerivative d φ) (x-y) := by
    rw [rareDirectionalDerivative_reflect hφ d x]
    funext y
    have hV : ContDiff ℝ ∞ (fun z => rareDirectionalDerivative d φ (x-z)) :=
      (rareDirectionalDerivative_contDiff hφ d).comp (contDiff_const.sub contDiff_id)
    have hNeg : rareDirectionalDerivative d (fun z => -rareDirectionalDerivative d φ (x-z)) y =
        -rareDirectionalDerivative d (fun z => rareDirectionalDerivative d φ (x-z)) y := by
      have h := ((hV.differentiable (by simp) y).hasFDerivAt.neg).fderiv
      rw [rareDirectionalDerivative,h,ContinuousLinearMap.neg_apply]
      rfl
    rw [hNeg,rareDirectionalDerivative_reflect (rareDirectionalDerivative_contDiff hφ d) d x,neg_neg]
  funext y
  simp only [rareStrongNegLaplacian,h₂]

def rareMollifierTest (φ : Coordinates 4 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (x : Coordinates 4) : RareWeakPDETest where
  value := fun y => φ (x-y)
  smooth := hφ.comp (contDiff_const.sub contDiff_id)
  compact := by
    have hK : IsCompact ((fun y => x-y) '' tsupport φ) :=
      hc.image (continuous_const.sub continuous_id)
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    intro y hy
    exact ⟨x-y,subset_tsupport _ hy,sub_sub_cancel _ _⟩

theorem rareMollify_weakNegativeLaplacian {u F φ : Coordinates 4 → ℝ}
    (hEq : hasWeakNegativeLaplacian4 u F) (hu : LocallyIntegrable u volume)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    rareStrongNegLaplacian (rareMollify φ u) = rareMollify φ F := by
  funext x
  have h := hEq (rareMollifierTest φ hφ hc x)
  rw [← rareStrongNegLaplacian_eq_test] at h
  change (∫ y,u y*rareStrongNegLaplacian (fun z => φ (x-z)) y) = ∫ y,F y*φ (x-y) at h
  rw [rareStrongNegLaplacian_reflect hφ x] at h
  rw [rareStrongNegLaplacian_rareMollify hφ hc hu]
  exact h

theorem rareMollify_add {φ f g : Coordinates 4 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (x : Coordinates 4) :
    rareMollify φ (fun y => f y+g y) x = rareMollify φ f x+rareMollify φ g x := by
  simp_rw [rareMollify,add_mul]
  exact integral_add (integral_rareMollify_integrable hφ hc hf x) (integral_rareMollify_integrable hφ hc hg x)

end FixedMass
