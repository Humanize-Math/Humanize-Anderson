import FixedMass.RareKatoSmooth
import FixedMass.RareRayleighSmoothGradient
import FixedMass.RareFormTestConvergence

/-! The smooth negative Laplacian and the distributional tests of §7
use the same Euclidean directional derivatives. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContDiff ENNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000
set_option maxRecDepth 3000

theorem rareDirectionalSecond_eq_iteratedFDeriv {g : Coordinates 4 → ℝ} (hg : ContDiff ℝ ∞ g)
    (d x : Coordinates 4) :
    rareDirectionalDerivative d (rareDirectionalDerivative d g) x =
      iteratedFDeriv ℝ 2 g x (fun _ => d) := by
  rw [iteratedFDeriv_two_apply]
  have h := (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp x
    (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ d) ∘ fderiv ℝ g) x d = _
  rw [h.fderiv]
  rfl

theorem rareStrongNegLaplacian_eq_test (k : RareWeakPDETest) :
    rareStrongNegLaplacian k.value = k.negativeLaplacian := by
  funext x
  simp only [rareStrongNegLaplacian,RareWeakPDETest.negativeLaplacian,
    rareDirectionalSecond_eq_iteratedFDeriv k.smooth]

private theorem integrable_mul_continuous_compact_right {g f : Coordinates 4 → ℝ}
    (hg : Continuous g) (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun x => g x*f x) :=
  (hg.mul hf).integrable_of_hasCompactSupport (by simpa only [mul_comm] using hfs.mul_right (f' := g))

theorem integral_directionalDerivative_mul_test_eq {g f : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) (d : Coordinates 4) :
    (∫ x,g x*rareDirectionalDerivative d f x) = -(∫ x,rareDirectionalDerivative d g x*f x) := by
  have hP : HasCompactSupport (fun x => g x*f x) := by simpa only [mul_comm] using hfs.mul_right (f' := g)
  have hD (x : Coordinates 4) :
      fderiv ℝ (fun y => g y*f y) x d =
        rareDirectionalDerivative d g x*f x+g x*rareDirectionalDerivative d f x := by
    have h := ((hg.differentiable (by simp) x).hasFDerivAt.mul
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [h]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      rareDirectionalDerivative]
    ring
  have h₁ := integrable_mul_continuous_compact_right
    (rareDirectionalDerivative_contDiff hg d).continuous hf.continuous hfs
  have h₂ := integrable_mul_continuous_compact_right hg.continuous
    (rareDirectionalDerivative_contDiff hf d).continuous (hfs.fderiv_apply (𝕜 := ℝ) d)
  have h := integral_directionalDerivative_zero (hg.mul hf) hP d
  simp_rw [hD] at h
  rw [integral_add h₁ h₂] at h
  linarith only [h]

theorem integral_directionalSecond_mul_test_eq {g f : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) (d : Coordinates 4) :
    (∫ x,g x*rareDirectionalDerivative d (rareDirectionalDerivative d f) x) =
      ∫ x,rareDirectionalDerivative d (rareDirectionalDerivative d g) x*f x := by
  rw [integral_directionalDerivative_mul_test_eq hg (rareDirectionalDerivative_contDiff hf d)
    (hfs.fderiv_apply (𝕜 := ℝ) d) d,
    integral_directionalDerivative_mul_test_eq (rareDirectionalDerivative_contDiff hg d) hf hfs d,neg_neg]

theorem integral_rareStrongNegLaplacian_mul_test_eq {g : Coordinates 4 → ℝ}
    (hg : ContDiff ℝ ∞ g) (k : RareWeakPDETest) :
    (∫ x,g x*k.negativeLaplacian x) = ∫ x,rareStrongNegLaplacian g x*k.value x := by
  let e (i : Fin 4) : Coordinates 4 := Pi.single i 1
  let D₂ (f : Coordinates 4 → ℝ) (i : Fin 4) := rareDirectionalDerivative (e i) (rareDirectionalDerivative (e i) f)
  have hL (i : Fin 4) : Integrable (fun x => g x*D₂ k.value i x) :=
    integrable_mul_continuous_compact_right hg.continuous
      (rareDirectionalDerivative_contDiff (rareDirectionalDerivative_contDiff k.smooth _) _).continuous
      ((k.compact.fderiv_apply (𝕜 := ℝ) (e i)).fderiv_apply (𝕜 := ℝ) (e i))
  have hR (i : Fin 4) : Integrable (fun x => D₂ g i x*k.value x) :=
    integrable_mul_continuous_compact_right
      (rareDirectionalDerivative_contDiff (rareDirectionalDerivative_contDiff hg _) _).continuous
      k.smooth.continuous k.compact
  rw [← rareStrongNegLaplacian_eq_test k]
  change (∫ x,g x*(-∑ i, D₂ k.value i x)) = ∫ x,(-∑ i, D₂ g i x)*k.value x
  simp_rw [mul_neg,neg_mul,Finset.mul_sum,Finset.sum_mul,integral_neg,
    integral_finset_sum _ (fun i _ => hL i),integral_finset_sum _ (fun i _ => hR i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_directionalSecond_mul_test_eq hg k.smooth k.compact (e i)

def hasWeakNegativeLaplacian4 (u F : Coordinates 4 → ℝ) : Prop :=
  ∀ k : RareWeakPDETest, (∫ x,u x*k.negativeLaplacian x) = ∫ x,F x*k.value x

theorem hasWeakNegativeLaplacian4_of_smooth {u : Coordinates 4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    hasWeakNegativeLaplacian4 u (rareStrongNegLaplacian u) :=
  integral_rareStrongNegLaplacian_mul_test_eq hu

end FixedMass
