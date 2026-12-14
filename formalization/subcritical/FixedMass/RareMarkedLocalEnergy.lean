import FixedMass.RareMarkedAddedProduct

/-! Identification of the local marked squared mass by the weak
marked-operator limit and the cutoff commutator. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

private theorem rareEuclideanCutoff_memLp (χ : Coordinates 4 → ℝ)
    (hχ : Measurable χ) (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : EuclideanRealL2) :
    MemLp (fun z => χ z*u z) 2 volume := by
  refine (Lp.memLp u).of_le (hχ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) (.of_forall fun z => ?_)
  rw [norm_mul,Real.norm_of_nonneg (h₀ z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h₁ z)

private def rareEuclideanCutoffValue (χ : Coordinates 4 → ℝ)
    (hχ : Measurable χ) (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : EuclideanRealL2) :
    EuclideanRealL2 :=
  (rareEuclideanCutoff_memLp χ hχ h₀ h₁ u).toLp _

private theorem rareEuclideanCutoffValue_coe (χ : Coordinates 4 → ℝ)
    (hχ : Measurable χ) (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : EuclideanRealL2) :
    ⇑(rareEuclideanCutoffValue χ hχ h₀ h₁ u) =ᵐ[volume] fun z => χ z*u z :=
  MemLp.coeFn_toLp _

private def rareEuclideanCutoffLinear (χ : Coordinates 4 → ℝ) (hχ : Measurable χ)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) : EuclideanRealL2 →ₗ[ℝ] EuclideanRealL2 where
  toFun := rareEuclideanCutoffValue χ hχ h₀ h₁
  map_add' u v := by
    let M := rareEuclideanCutoffValue χ hχ h₀ h₁
    apply Lp.ext
    filter_upwards [rareEuclideanCutoffValue_coe χ hχ h₀ h₁ (u+v),
      rareEuclideanCutoffValue_coe χ hχ h₀ h₁ u,rareEuclideanCutoffValue_coe χ hχ h₀ h₁ v,
      Lp.coeFn_add u v,Lp.coeFn_add (M u) (M v)] with z hA hU hV hEq hM
    change (M (u+v)) z = (M u+M v) z
    rw [hA,hEq,hM,Pi.add_apply,Pi.add_apply,hU,hV,mul_add]
  map_smul' c u := by
    let M := rareEuclideanCutoffValue χ hχ h₀ h₁
    apply Lp.ext
    filter_upwards [rareEuclideanCutoffValue_coe χ hχ h₀ h₁ (c • u),
      rareEuclideanCutoffValue_coe χ hχ h₀ h₁ u,Lp.coeFn_smul c u,Lp.coeFn_smul c (M u)] with z hA hU hEq hM
    change M (c • u) z = (c • M u) z
    rw [hA,hEq,hM,Pi.smul_apply,Pi.smul_apply,hU]
    simp only [smul_eq_mul]
    ring

def rareEuclideanCutoffMultiplication (χ : Coordinates 4 → ℝ) (hχ : Measurable χ)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 :=
  (rareEuclideanCutoffLinear χ hχ h₀ h₁).mkContinuous 1 fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [rareEuclideanCutoffValue_coe χ hχ h₀ h₁ u] with z hz
    change ‖rareEuclideanCutoffValue χ hχ h₀ h₁ u z‖ ≤ 1*‖u z‖
    rw [hz,norm_mul,Real.norm_of_nonneg (h₀ z)]
    exact mul_le_mul_of_nonneg_right (h₁ z) (norm_nonneg _)

theorem rareEuclideanCutoffMultiplication_coe (χ : Coordinates 4 → ℝ) (hχ : Measurable χ)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u : EuclideanRealL2) :
    ⇑(rareEuclideanCutoffMultiplication χ hχ h₀ h₁ u) =ᵐ[volume] fun z => χ z*u z :=
  rareEuclideanCutoffValue_coe χ hχ h₀ h₁ u

theorem rareEuclideanCutoffMultiplication_inner (χ : Coordinates 4 → ℝ) (hχ : Measurable χ)
    (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (u v : EuclideanRealL2) :
    ⟪u,rareEuclideanCutoffMultiplication χ hχ h₀ h₁ v⟫_ℝ = ∫ z,χ z*(u z*v z) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rareEuclideanCutoffValue_coe χ hχ h₀ h₁ v] with z hz
  change ⟪u z,rareEuclideanCutoffValue χ hχ h₀ h₁ v z⟫_ℝ = _
  rw [hz,RCLike.inner_apply',RCLike.conj_to_real]
  ring

theorem tendsto_rareMarkedLocalEnergy
    (W J : ℕ × ℕ → EuclideanRealL2 →L[ℝ] EuclideanRealL2)
    {C μ : ℝ} (hC : 0 ≤ C) (hW : ∀ᶠ p in rareIteratedLimit, ‖W p‖ ≤ C)
    (hJ : ∀ p x y, ⟪W p x,W p y⟫_ℝ = ⟪x,J p y⟫_ℝ)
    (hWeak : ∀ x y, Tendsto (fun p => ⟪x,J p y⟫_ℝ) rareIteratedLimit (𝓝 (μ*⟪x,y⟫_ℝ)))
    (χ : Coordinates 4 → ℝ) (hχ : Measurable χ) (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1)
    (hComm : ∀ f : EuclideanRealL2,
      let M := rareEuclideanCutoffMultiplication χ hχ h₀ h₁
      Tendsto (fun p => M (W p f)-W p (M f)) rareIteratedLimit (𝓝 0)) (f : EuclideanRealL2) :
    Tendsto (fun p => ∫ z,χ z*(W p f z)^2) rareIteratedLimit (𝓝 (μ*(∫ z,χ z*(f z)^2))) := by
  have h := tendsto_marked_local_product_of_commutator W J
    (rareEuclideanCutoffMultiplication χ hχ h₀ h₁) μ C hC hW hJ hWeak hComm f f
  simp_rw [rareEuclideanCutoffMultiplication_inner] at h
  simpa only [pow_two] using h

end FixedMass
