import FixedMass.PhysicalTerminalCovarianceNativeDensity
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback

/-! The canonical terminal covariance series is exactly the joint
variance of the Gaussian kernel and the same original white noise. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalCovarianceTarget_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem jointVariance_eq_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (b : ℝ) (h q : Lp ℝ 2 ν) :
    jointVariance b h q = ∫ x, b⁻¹^4*(q x)^2+2*b⁻¹*q x*h x+(h x)^2 ∂ν := by
  have hI : Integrable (fun x ↦ h x*h x) ν := (Lp.memLp h).integrable_mul (Lp.memLp h)
  have hQ : Integrable (fun x ↦ q x*q x) ν := (Lp.memLp q).integrable_mul (Lp.memLp q)
  have hM : Integrable (fun x ↦ q x*h x) ν := (Lp.memLp q).integrable_mul (Lp.memLp h)
  have hNormH : ‖h‖^2 = ∫ x, h x*h x ∂ν := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def] <;> rfl
  have hNormQ : ‖q‖^2 = ∫ x, q x*q x ∂ν := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def] <;> rfl
  have hMix : ⟪h,q⟫_ℝ = ∫ x, q x*h x ∂ν := by
    rw [L2.inner_def] <;> rfl
  have hEq : (fun x ↦ b⁻¹^4*(q x)^2+2*b⁻¹*q x*h x+(h x)^2) =
      (fun x ↦ b⁻¹^4*(q x*q x)+(2*b⁻¹)*(q x*h x)+h x*h x) := by
    funext x
    ring
  unfold jointVariance
  rw [hNormH,hNormQ,hMix,hEq]
  let Q (x : X) := b⁻¹^4*(q x*q x)
  let M (x : X) := (2*b⁻¹)*(q x*h x)
  let I (x : X) := h x*h x
  have hQ' : Integrable Q ν := hQ.const_mul _
  have hM' : Integrable M ν := hM.const_mul _
  have hA : (∫ x, Q x+M x+I x ∂ν) = (∫ x, Q x ∂ν)+(∫ x, M x ∂ν)+(∫ x, I x ∂ν) :=
    (integral_add (hQ'.add hM') hI).trans (congrArg (fun z ↦ z+(∫ x, I x ∂ν)) (integral_add hQ' hM'))
  change _ = ∫ x, Q x+M x+I x ∂ν
  rw [hA]
  simp only [Q,M,I,integral_const_mul]
  ring

private theorem ae_coeFn_finset_sum_realTorusL2 {J : Type*} (s : Finset J) (f : J → RealTorusL2) :
    ⇑(∑ j ∈ s, f j) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Pi.zero_def] using (Lp.coeFn_zero ℝ 2 (volume : Measure UnitTorus))
  | @insert j s hj hS =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (f j) (∑ i ∈ s, f i),hS] with x hx hxs
    rw [hx,Pi.add_apply,hxs]

set_option maxHeartbeats 2300000 in
theorem canonicalTerminalMixed_covarianceSeries_eq_jointVariance
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {m strength : ℝ}
    (hm : 0 < m) (φ : UnitTorusMollifier)
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {n : ℕ} (t : EuclideanSpace ℝ (Fin n)) (ht : ∀ j, 0 ≤ t j)
    (F : Fin n → C(UnitTorus, ℂ))
    (hF : ∀ j, ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F j (torusProjection4 1 x)))
    (hf : ∀ j, torusInitialDataL2 (F j) = weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t j) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    let a (j : Fin n) := unitNativeGreenFourierCoefficient m hm (F j)
    let b (i : Grid 4 × Grid 4) := ∑ j, conj (a j i.1)*a j i.2
    let w := physicalTerminalNativeModeWeight b t
    let tests := physicalTerminalNativeModeTest (n := n)
    let H (a : Fin 2 → PhysicalTerminalNativeMode n) (b : Fin 2 → Fin 2) :=
      physicalTerminalModeCovarianceLimit (((beta strength)⁻¹^4 : ℝ) : ℂ) (beta strength)⁻¹
        (tests (a 0)).species (tests (a 1)).species (fun i ↦ (physicalFourierSignArray tests a b i).1)
        (fun i ↦ (physicalFourierSignArray tests a b i).2)
    (∑' z, physicalFourierCovarianceSummand tests w H z).re =
      jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t) := by
  classical
  intro M a b w tests H
  let D := physicalFourierDiagonalDensitySeries tests w
  have hweighted := physicalTerminalNativeModeWeight_summable b t (summable_native_green_weighted_coefficients hm F hF)
  have hw : Summable (fun j ↦ |w j|) := Summable.of_nonneg_of_le (fun j ↦ abs_nonneg (w j))
    (fun j ↦ le_mul_of_one_le_right (abs_nonneg _) (one_le_physicalFourierComponentWeight _)) hweighted
  have hSeries := physicalFourierCovarianceSeries_eq_densities (((beta strength)⁻¹^4 : ℝ) : ℂ) (beta strength)⁻¹
    tests w hw
  change (∑' z, physicalFourierCovarianceSummand tests w H z).re = _ at hSeries
  rw [hSeries,jointVariance_eq_integral]
  have hN : (D 1 : UnitTorus → ℝ) =ᵐ[(volume : Measure UnitTorus)] M.noiseDirection t := by
    have hTo := canonicalTerminalNoiseDirectionTest_toLp P m hm strength φ W W' hind t
    have hAE := (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus)
      (canonicalTerminalNoiseDirectionTest t)).symm
    rw [hTo] at hAE
    have hD₁ : (D 1 : UnitTorus → ℝ) =ᵐ[(volume : Measure UnitTorus)] canonicalTerminalNoiseDirectionTest t :=
      ae_of_all _ fun x ↦ (physicalFourierDiagonalDensitySeries_native hm F hF t x).2
    exact hD₁.trans hAE
  have hG (j : Fin n) : (fun x ↦ ‖unitNativeGreenContinuous m hm (F j) x‖^2) =ᵐ[(volume : Measure UnitTorus)]
      fun x ↦ t j*(M.probe j).greenTest x := by
    let q := M.probe j
    let u := bareGreen m hm (q.test)
    let c : ℂ := Real.sqrt (t j)
    have hC : bareGreen m hm (torusInitialDataL2 (F j)) = c • u := by
      rw [hf j]
      change bareGreen m hm (c • q.test) = _
      rw [map_smul]
    filter_upwards [ae_unitNativeGreenContinuous_eq hm (F j) (hF j),Lp.coeFn_smul c u,q.real_green,
      greenProductTest_coe m hm q.test q.test q.green_memLp] with x hx hcx hr hq
    change ‖unitNativeGreenContinuous m hm (F j) x‖^2 = t j*q.greenTest x
    rw [hx,hC,hcx,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (ht j)]
    congr 1
    change _ = greenProductTest m hm q.test q.test q.green_memLp x
    rw [hq,Complex.sq_norm,Complex.normSq_apply]
    change (u x).re*(u x).re+(u x).im*(u x).im = (u x).re*(u x).re
    rw [show (u x).im = 0 from hr,zero_mul,add_zero]
  have hD : (D 0 : UnitTorus → ℝ) =ᵐ[(volume : Measure UnitTorus)] M.kernelDirection t := by
    filter_upwards [ae_all_iff.2 hG,
      ae_coeFn_finset_sum_realTorusL2 Finset.univ (fun j : Fin n ↦ t j • (M.probe j).greenTest),
      ae_all_iff.2 (fun j : Fin n ↦ Lp.coeFn_smul (t j) (M.probe j).greenTest)] with x hx hsum hsmul
    rw [(physicalFourierDiagonalDensitySeries_native hm F hF t x).1]
    change _ = (∑ j : Fin n, t j • (M.probe j).greenTest) x
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsmul j,Pi.smul_apply,smul_eq_mul,hx j]
  apply integral_congr_ae
  filter_upwards [hD,hN] with x hx hy
  change (((beta strength)⁻¹^4 : ℝ) : ℂ).re * (D 0 x)^2 +
    2*(beta strength)⁻¹*D 0 x*D 1 x + (D 1 x)^2 = _
  simp only [Complex.ofReal_re,hx,hy]

set_option maxHeartbeats 1500000 in
theorem canonicalTerminalDiagonal_covarianceSeries_eq_jointVariance
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (f : UnitTorusRapidCoefficientSpace) :
    let F (_ : Fin 1) := unitTorusNativeRapidTest f
    let c (j : Fin 1) := unitNativeGreenFourierCoefficient m hm (F j)
    let b (i : Grid 4 × Grid 4) := ∑ j, conj (c j i.1)*c j i.2
    let t : EuclideanSpace ℝ (Fin 0) := 0
    let w := physicalTerminalNativeModeWeight b t
    let tests := physicalTerminalNativeModeTest (n := 0)
    let H (a : Fin 2 → PhysicalTerminalNativeMode 0) (b : Fin 2 → Fin 2) :=
      physicalTerminalModeCovarianceLimit (((beta strength)⁻¹^4 : ℝ) : ℂ) (beta strength)⁻¹
        (tests (a 0)).species (tests (a 1)).species (fun i ↦ (physicalFourierSignArray tests a b i).1)
        (fun i ↦ (physicalFourierSignArray tests a b i).2)
    (∑' z, physicalFourierCovarianceSummand tests w H z).re =
      jointVariance (beta strength) 0 (unitTorusRapidPhysicalProbe m hm f).greenTest := by
  intro F c b t w tests H
  let D := physicalFourierDiagonalDensitySeries tests w
  let q := unitTorusRapidPhysicalProbe m hm f
  have hF (j : Fin 1) : ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F j (torusProjection4 1 x)) :=
    unitTorusNativeRapidTest_smooth f
  have hweighted := physicalTerminalNativeModeWeight_summable b t (summable_native_green_weighted_coefficients hm F hF)
  have hw : Summable (fun j ↦ |w j|) := Summable.of_nonneg_of_le (fun j ↦ abs_nonneg (w j))
    (fun j ↦ le_mul_of_one_le_right (abs_nonneg _) (one_le_physicalFourierComponentWeight _)) hweighted
  have hSeries := physicalFourierCovarianceSeries_eq_densities (((beta strength)⁻¹^4 : ℝ) : ℂ) (beta strength)⁻¹
    tests w hw
  change (∑' z, physicalFourierCovarianceSummand tests w H z).re = _ at hSeries
  rw [hSeries,jointVariance_eq_integral]
  have hN : (D 1 : UnitTorus → ℝ) =ᵐ[(volume : Measure UnitTorus)] (0 : RealTorusL2) := by
    have hD₁ : (D 1 : UnitTorus → ℝ) =ᵐ[(volume : Measure UnitTorus)] (0 : UnitTorus → ℝ) := ae_of_all _ fun x ↦ by
      rw [(physicalFourierDiagonalDensitySeries_native hm F hF t x).2]
      simp [canonicalTerminalNoiseDirectionTest]
    exact hD₁.trans (Lp.coeFn_zero ℝ 2 (volume : Measure UnitTorus)).symm
  have hG := ae_unitNativeGreenContinuous_eq hm (F 0) (hF 0)
  change (unitNativeGreenContinuous m hm (F 0) : UnitTorus → ℂ) =ᵐ[(volume : Measure UnitTorus)]
    (bareGreen m hm (torusInitialDataL2 (unitTorusNativeRapidTest f)) : UnitTorus → ℂ) at hG
  rw [unitTorusNativeRapidTest_toL2] at hG
  have hD : (D 0 : UnitTorus → ℝ) =ᵐ[(volume : Measure UnitTorus)] q.greenTest := by
    filter_upwards [hG,q.real_green,greenProductTest_coe m hm q.test q.test q.green_memLp] with x hx hr hq
    rw [(physicalFourierDiagonalDensitySeries_native hm F hF t x).1,Fin.sum_univ_one,hx]
    change ‖bareGreen m hm q.test x‖^2 = greenProductTest m hm q.test q.test q.green_memLp x
    rw [hq,Complex.sq_norm,Complex.normSq_apply,hr,zero_mul,add_zero]
  apply integral_congr_ae
  filter_upwards [hD,hN] with x hx hy
  change (((beta strength)⁻¹^4 : ℝ) : ℂ).re * (D 0 x)^2 +
    2*(beta strength)⁻¹*D 0 x*D 1 x + (D 1 x)^2 = _
  simp only [Complex.ofReal_re,hx,hy,q]

end
end FixedMass
