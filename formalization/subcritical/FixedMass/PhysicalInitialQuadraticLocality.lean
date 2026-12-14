import FixedMass.PhysicalInitialQuadraticPairing
import FixedMass.PhysicalKernelSourceCellLocality
import FixedMass.PhysicalHeatMultiplierLocality

/-! Locality of the actual initial quadratic cell pairing after the two
outer heat probes have been separated from the test. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
private theorem exists_abs_physicalQuadraticCorrectionKernel_le {m δ α M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {ρ : ℝ} (hρ : 0 < ρ), ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 2*(α*ρ^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (ω : Ω), ρ^2*U.bound ≤ M →
      physicalScreeningGapAt m hm hρ δ (U.operator ω) → ∀ x y : UnitTorus,
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      |physicalQuadraticCorrectionKernel hm hρ ht U ((x,y),ω)| ≤
        B*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ))) := by
  obtain ⟨A,γ,hA,hγ,hQ⟩ := exists_smoothedEffective_sub_multiplier_le_of_two_local_bounds hm hδ hα
  refine ⟨A*M^2,γ,by positivity,hγ,?_⟩
  intro Ω _ ρ hρ h₁ hπ hTime U ω hBound hGap x y ht
  have hLocal (u v : UnitTorus) : |U.value (ω,v)| ≤ U.bound*Real.exp (γ*(dist v u/ρ)) :=
    (U.abs_le_bound (ω,v)).trans (le_mul_of_one_le_right U.bound_nonneg (Real.one_le_exp (by positivity)))
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let Q := physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y) -
      physicalHeatSmoothedKernel ht (U.operator ω) (x,y)
  let E := Real.exp (-(γ*(dist x y/ρ)))
  have hb : 0 ≤ ρ^2*U.bound := mul_nonneg (sq_nonneg _) U.bound_nonneg
  have hScale : ρ^6*‖Q‖ ≤ A*(ρ^2*U.bound)*(ρ^2*U.bound)*E :=
    hQ hρ h₁ hπ hTime U ω hGap x y U.bound_nonneg U.bound_nonneg (hLocal x) (hLocal y)
  have h := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm Q) (pow_nonneg hρ.le 6)).trans hScale
  have hProduct : A*(ρ^2*U.bound)*(ρ^2*U.bound)*E ≤ A*M^2*E := by
    rw [mul_assoc A,← pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hBound 2) hA)
      (Real.exp_nonneg _)
  have hDiv : |Q.re| ≤ A*M^2*E/ρ^6 := (le_div_iff₀ (pow_pos hρ 6)).2 (by
    rw [mul_comm]
    exact h.trans hProduct)
  exact hDiv.trans_eq (by rw [div_eq_mul_inv,inv_pow]; ring)

set_option maxHeartbeats 1300000 in
private theorem exists_abs_physicalQuadraticCorrectionKernel_sub_local {m δ α M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {ρ R : ℝ} (hρ : 0 < ρ), ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) →
      ∀ (z x y : UnitTorus), dist x z ≤ R/(32*Real.pi) → dist y z ≤ R/(32*Real.pi) →
      ∀ (U U' : ScreeningPotentialSection Ω) (ω ω' : Ω), ρ^2*(U.bound+U'.bound) ≤ M →
      physicalScreeningGapAt m hm hρ δ (U.operator ω) →
      physicalScreeningGapAt m hm hρ δ (U'.operator ω') →
      (∀ᵐ v ∂(volume : Measure UnitTorus), v ∈ Metric.closedBall z R → U'.value (ω',v) = U.value (ω,v)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      |physicalQuadraticCorrectionKernel hm hρ ht U ((x,y),ω) -
        physicalQuadraticCorrectionKernel hm hρ ht U' ((x,y),ω')| ≤ B*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) := by
  obtain ⟨C,γC,hC,hγC,hV⟩ := exists_physicalHeatSmoothedKernel_comparison_uniform hm hδ hα
  obtain ⟨D,hD,hU⟩ := exists_physicalHeatSmoothedKernel_multiplier_difference_local hα hM
  let γ := min γC (1/3)
  refine ⟨C+D,γ,by positivity,lt_min hγC (by norm_num),?_⟩
  intro Ω _ ρ R hρ hρ₁ hπ hTime hRadius z x y hx hy U U' ω ω' hBound hGap hGap' hAgree ht
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V := physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)
  let V' := physicalHeatSmoothedKernel ht (effectivePotential K (U'.operator ω')) (x,y)
  let A := physicalHeatSmoothedKernel ht (U.operator ω) (x,y)
  let A' := physicalHeatSmoothedKernel ht (U'.operator ω') (x,y)
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρ.le.trans hRadius)
    simpa only [zero_mul] using h
  have hExp {κ : ℝ} (hκ : γ ≤ κ) :
      Real.exp (-(κ*(R/ρ))) ≤ Real.exp (-(γ*(R/ρ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (div_nonneg hR₀ hρ.le)))
  have hCV : ‖V-V'‖ ≤ C*ρ⁻¹^6*Real.exp (-γC*(R/ρ)) :=
    hV hρ hρ₁ hπ hTime hRadius z x y hx hy U U' ω ω' hGap hGap' hAgree
  have hTime' : 2*(α*ρ^2) ≤ 1 := by linarith only [hTime]
  have hCU : ‖A-A'‖ ≤ D*ρ⁻¹^6*Real.exp (-(1/3*(R/ρ))) :=
    hU hρ hρ₁ hTime' hRadius z x y hx U U' ω ω' hBound hAgree
  have hE : Real.exp (-γC*(R/ρ)) ≤ Real.exp (-(γ*(R/ρ))) := by
    simpa only [neg_mul] using hExp (min_le_left γC (1/3))
  have hV₀ : ‖V-V'‖ ≤ C*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) :=
    hCV.trans (mul_le_mul_of_nonneg_left hE (show 0 ≤ C*ρ⁻¹^6 by positivity))
  have hU₀ : ‖A-A'‖ ≤ D*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) :=
    hCU.trans (mul_le_mul_of_nonneg_left (hExp (min_le_right γC (1/3))) (show 0 ≤ D*ρ⁻¹^6 by positivity))
  change |(V-A).re-(V'-A').re| ≤ _
  rw [← Complex.sub_re,show (V-A)-(V'-A') = (V-V')-(A-A') by ring]
  exact ((Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add hV₀ hU₀))).trans_eq (by ring)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3000 in
theorem exists_physicalQuadraticSourceCell_locality {m δ α M : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {ρ R : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ), ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) → ∀ (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (ρ/2) → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ (U U' : ScreeningPotentialSection Ω) (ω ω' : Ω), ρ^2*(U.bound+U'.bound) ≤ M →
      physicalScreeningGapAt m hm hρ δ (U.operator ω) →
      physicalScreeningGapAt m hm hρ δ (U'.operator ω') →
      (∀ᵐ v ∂(volume : Measure UnitTorus), v ∈ Metric.closedBall z R → U'.value (ω',v) = U.value (ω,v)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      |physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ ht U) ψ S ω -
        physicalKernelSourceCellPairing (physicalQuadraticCorrectionKernel hm hρ ht U') ψ S ω'| ≤
        w*B*ρ^2*Real.exp (-(γ*(R/ρ))) := by
  obtain ⟨A,γA,hA,hγA,hFar⟩ := exists_abs_physicalQuadraticCorrectionKernel_le hm hδ hα hM
  obtain ⟨C,γC,hC,hγC,hNear⟩ := exists_abs_physicalQuadraticCorrectionKernel_sub_local hm hδ hα hM
  let γ := min γA γC
  have hγ : 0 < γ := lt_min hγA hγC
  obtain ⟨B,hB,hCell⟩ := exists_abs_physicalKernelSourceCellPairing_sub_le_of_near_exp hγ
  let D := max A C
  have hD : 0 ≤ D := hA.trans (le_max_left _ _)
  refine ⟨B*D,γ/(128*Real.pi),by positivity,by positivity,?_⟩
  intro Ω _ ρ R _ hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume U U' ω ω' hBound hGap hGap' hAgree ψ w hw hψ ht
  have hTime' : 2*(α*ρ^2) ≤ 1 := by linarith only [hTime]
  let F (V : ScreeningPotentialSection Ω) (p : Ω) : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨fun x ↦ physicalQuadraticCorrectionKernel hm hρ ht V (x,p),
      continuous_physicalQuadraticCorrectionKernel hm hρ ht V p⟩
  have hExp {κ t : ℝ} (hκ : γ ≤ κ) (ht₀ : 0 ≤ t) :
      Real.exp (-(κ*t)) ≤ Real.exp (-(γ*t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ ht₀))
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρ.le.trans hRadius)
    simpa only [zero_mul] using h
  have hGlobal (V : ScreeningPotentialSection Ω) (p : Ω) (hV : ρ^2*V.bound ≤ M)
      (hGapV : physicalScreeningGapAt m hm hρ δ (V.operator p))
      (x y : UnitTorus) : |F V p (x,y)| ≤ D*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ))) := by
    have h : |F V p (x,y)| ≤ A*ρ⁻¹^6*Real.exp (-(γA*(dist x y/ρ))) :=
      hFar hρ hρ₁ hπ hTime' V p hV hGapV x y
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left A C) (by positivity))
      (hExp (min_le_left _ _) (div_nonneg dist_nonneg hρ.le)) (Real.exp_nonneg _) (by positivity))
  have hU₀ : ρ^2*U.bound ≤ M := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right U'.bound_nonneg) (sq_nonneg _)).trans hBound
  have hU₁ : ρ^2*U'.bound ≤ M := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left U.bound_nonneg) (sq_nonneg _)).trans hBound
  have hLocal (x y : UnitTorus) (hx : dist x z ≤ R/(32*Real.pi)) (hy : dist y z ≤ R/(32*Real.pi)) :
      |F U ω (x,y)-F U' ω' (x,y)| ≤ D*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) := by
    have h : |F U ω (x,y)-F U' ω' (x,y)| ≤ C*ρ⁻¹^6*Real.exp (-(γC*(R/ρ))) :=
      hNear hρ hρ₁ hπ hTime hRadius z x y hx hy U U' ω ω' hBound hGap hGap' hAgree
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right A C) (by positivity))
      (hExp (min_le_right _ _) (div_nonneg hR₀ hρ.le)) (Real.exp_nonneg _) (by positivity))
  exact (hCell hρ hRadius z S hS hSball hSVolume (F U ω) (F U' ω') hD
    (hGlobal U ω hU₀ hGap) (hGlobal U' ω' hU₁ hGap') hLocal ψ hw hψ).trans_eq (by ring)

end FixedMass
