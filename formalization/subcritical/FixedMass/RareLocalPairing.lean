import FixedMass.RareWeakHeatTest
import PAM4D.BridgeWeakerSobolev

/-! Analytic part of the local distribution pairing in §7.3. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal InnerProductSpace Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000

theorem exists_rareSmoothTest_bound (k : RareWeakPDETest) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Coordinates 4, ‖k.value x‖ ≤ B := by
  obtain ⟨A,hA⟩ := k.compact.exists_bound_of_continuousOn k.smooth.continuous.continuousOn
  refine ⟨max A 0,le_max_right _ _,fun x => ?_⟩
  by_cases h : x ∈ tsupport k.value
  · exact (hA x h).trans (le_max_left _ _)
  · have hZero : k.value x = 0 :=
      Classical.not_not.mp (fun hn => h (subset_closure (show x ∈ Function.support k.value from hn)))
    rw [hZero,norm_zero]
    exact le_max_right _ _

private theorem rareMultiplication_diff_norm_le
    (a b : Coordinates 4 → ℝ) (ha : Measurable a) (hb : Measurable b)
    {B d : ℝ} (hB : 0 ≤ B) (hA : ∀ x, ‖a x‖ ≤ B) (hB' : ∀ x, ‖b x‖ ≤ B)
    (hd : 0 ≤ d) (hDiff : ∀ x, ‖a x-b x‖ ≤ d) (f : EuclideanRealL2) :
    let M := boundedRealL2Multiply a ha hB hA
    let N := boundedRealL2Multiply b hb hB hB'
    ‖M f-N f‖ ≤ d * ‖f‖ := by
  intro M N
  have h := Lp.norm_le_norm_of_ae_le (μ := (volume : Measure (Coordinates 4)))
    (f := M f-N f) (g := d • f) (by
      filter_upwards [Lp.coeFn_sub (M f) (N f),Lp.coeFn_smul d f,
        boundedRealL2Multiply_coe ha hB hA f,boundedRealL2Multiply_coe hb hB hB' f]
        with x h₁ h₂ h₃ h₄
      rw [h₁,h₂,Pi.sub_apply,Pi.smul_apply,h₃,h₄,smul_eq_mul,← sub_mul,norm_mul,norm_mul,
        Real.norm_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (hDiff x) (norm_nonneg _))
  simpa only [norm_smul,Real.norm_of_nonneg hd] using h

/-- The local distribution product converges for the exact smoothed tests
and cut off, smoothed solutions. -/
theorem tendsto_rareSmoothed_localDistributionPairing
    (k : RareWeakPDETest) (h u : EuclideanRealL2) (χ : Coordinates 4 → ℝ)
    (hχ : Measurable χ) {B : ℝ} (hB : 0 ≤ B) (hχBound : ∀ x, ‖χ x‖ ≤ B)
    (hPlateau : ∀ x, k.value x * χ x = k.value x)
    (s t : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) :
    let M := boundedRealL2Multiply χ hχ hB hχBound
    let v (j : ℕ) := M (rareEuclideanHeatAtTime (s j) u)
    Tendsto (fun j => ∫ x, h x * rareScaledHeatFn (t j) k.value x *
      rareEuclideanHeatAtTime (t j) (v j) x)
      atTop (𝓝 (∫ x, h x * k.value x * u x)) := by
  intro M v
  obtain ⟨A,hA,hK⟩ := exists_rareSmoothTest_bound k
  obtain ⟨C,hC,hUniform⟩ := exists_rareSmoothTest_uniform_heat_error k
  let ψ := k.value
  let φ (j : ℕ) := rareScaledHeatFn (t j) k.value
  have hψ : Measurable ψ := k.smooth.continuous.measurable
  have hφ (j : ℕ) : Measurable (φ j) := rareScaledHeatFn_measurable (t j) hψ
  have hΦ (j : ℕ) (x : Coordinates 4) : ‖φ j x‖ ≤ A := rareScaledHeatFn_bound (t j) k.value hK x
  let K : EuclideanRealL2 →L[ℝ] EuclideanRealL2 := boundedRealL2Multiply ψ hψ hA hK
  let Q (j : ℕ) : EuclideanRealL2 →L[ℝ] EuclideanRealL2 := boundedRealL2Multiply (φ j) (hφ j) hA (hΦ j)
  have hKH : Tendsto (fun j => Q j h) atTop (𝓝 (K h)) := by
    apply (tendsto_iff_dist_tendsto_zero).2
    have hδ : Tendsto (fun j => (C * Real.sqrt (t j)) * ‖h‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.sqrt_zero,mul_zero,zero_mul] using
        (((Real.continuous_sqrt.tendsto 0).comp ht).const_mul C).mul_const ‖h‖
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun j => ?_) hδ
    rw [dist_eq_norm]
    exact rareMultiplication_diff_norm_le (φ j) ψ (hφ j) hψ hA (hΦ j) hK
      (mul_nonneg hC (Real.sqrt_nonneg _)) (hUniform (t j)) h
  have hv : Tendsto v atTop (𝓝 (M u)) :=
    (M.continuous.tendsto _).comp ((tendsto_rareEuclideanHeatAtTime_zero u).comp hs)
  have hW := tendsto_rareEuclideanHeatAtTime_apply_of_tendsto_zero ht hv
  have hInner : Tendsto (fun j => ⟪Q j h,rareEuclideanHeatAtTime (t j) (v j)⟫_ℝ)
      atTop (𝓝 ⟪K h,M u⟫_ℝ) := hKH.inner hW
  have hLim : ⟪K h,M u⟫_ℝ = ∫ x, h x * k.value x * u x := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [boundedRealL2Multiply_coe hψ hA hK h,
      boundedRealL2Multiply_coe hχ hB hχBound u] with x h₁ h₂
    change ⟪K h x,M u x⟫_ℝ = h x * k.value x * u x
    rw [h₁,h₂,RCLike.inner_apply',RCLike.conj_to_real]
    change (k.value x * h x) * (χ x * u x) = _
    rw [show (k.value x*h x)*(χ x*u x) = (k.value x*χ x)*(h x*u x) by ring,hPlateau]
    ring
  rw [hLim] at hInner
  refine hInner.congr' (.of_forall fun j => ?_)
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedRealL2Multiply_coe (hφ j) hA (hΦ j) h] with x hx
  change ⟪Q j h x,rareEuclideanHeatAtTime (t j) (v j) x⟫_ℝ = _
  rw [hx,RCLike.inner_apply',RCLike.conj_to_real]
  change (φ j x * h x) * rareEuclideanHeatAtTime (t j) (v j) x =
    h x * φ j x * rareEuclideanHeatAtTime (t j) (v j) x
  ring

end FixedMass
