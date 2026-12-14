import FixedMass.PhysicalKernelSourceCellLocality
import FixedMass.PhysicalHeatKernelUniformComparison
import FixedMass.PhysicalHeatKernelSpatialDecay

/-! Source-cell locality for an ordinary effective kernel with a
screened gap, and hence for a difference of two such kernels. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalEffectiveKernelSourceCell_locality {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {ρ R : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ), ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) → ∀ (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (ρ/2) → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ (U U' : ScreeningPotentialSection Ω) (ω ω' : Ω),
      physicalScreeningGapAt m hm hρ δ (U.operator ω) →
      physicalScreeningGapAt m hm hρ δ (U'.operator ω') →
      (∀ᵐ v ∂(volume : Measure UnitTorus), v ∈ Metric.closedBall z R → U'.value (ω',v) = U.value (ω,v)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      |physicalKernelSourceCellPairing
          (fun p ↦ (physicalHeatSmoothedKernel ht (effectivePotential K (U.operator p.2)) p.1).re)
          ψ S ω -
        physicalKernelSourceCellPairing
          (fun p ↦ (physicalHeatSmoothedKernel ht (effectivePotential K (U'.operator p.2)) p.1).re)
          ψ S ω'| ≤ w*B*ρ^2*Real.exp (-(γ*(R/ρ))) := by
  obtain ⟨A,γA,hA,hγA,hPoint⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  obtain ⟨C,γC,hC,hγC,hNear⟩ := exists_physicalHeatSmoothedKernel_comparison_uniform hm hδ hα
  let γ := min γA γC
  have hγ : 0 < γ := lt_min hγA hγC
  obtain ⟨B,hB,hCell⟩ := exists_abs_physicalKernelSourceCellPairing_sub_le_of_near_exp hγ
  let M := max A C
  have hM : 0 ≤ M := hA.trans (le_max_left _ _)
  refine ⟨B*M,γ/(128*Real.pi),by positivity,by positivity,?_⟩
  intro Ω _ ρ R _ hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume U U' ω ω' hGap hGap' hAgree ψ w hw hψ K ht
  let F (V : ScreeningPotentialSection Ω) (p : Ω) : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨fun z ↦ (physicalHeatSmoothedKernel ht (effectivePotential K (V.operator p)) z).re,
      Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht (effectivePotential K (V.operator p)))⟩
  have hExp {κ t : ℝ} (hκ : γ ≤ κ) (ht₀ : 0 ≤ t) :
      Real.exp (-κ*t) ≤ Real.exp (-(γ*t)) := by
    simpa only [neg_mul] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hκ) ht₀)
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρ.le.trans hRadius)
    simpa only [zero_mul] using h
  have hFar (V : ScreeningPotentialSection Ω) (p : Ω)
      (hGapV : physicalScreeningGapAt m hm hρ δ (V.operator p)) (x y : UnitTorus) :
      |F V p (x,y)| ≤ M*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ))) := by
    have hD : ‖physicalHeatSmoothedKernel ht (effectivePotential K (V.operator p)) (x,y)‖ ≤
        A*ρ⁻¹^6*Real.exp (-γA*(dist x y/ρ)) := hPoint hρ hρ₁ hπ hTime V p hGapV x y
    refine (Complex.abs_re_le_norm _).trans (hD.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left A C) (by positivity))
      (hExp (min_le_left _ _) (div_nonneg dist_nonneg hρ.le)) (Real.exp_nonneg _) (by positivity)
  have hLocal (x y : UnitTorus) (hx : dist x z ≤ R/(32*Real.pi)) (hy : dist y z ≤ R/(32*Real.pi)) :
      |F U ω (x,y)-F U' ω' (x,y)| ≤ M*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) := by
    let V := physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (x,y)
    let V' := physicalHeatSmoothedKernel ht (effectivePotential K (U'.operator ω')) (x,y)
    have hC₀ : ‖V-V'‖ ≤ C*ρ⁻¹^6*Real.exp (-γC*(R/ρ)) :=
      hNear hρ hρ₁ hπ hTime hRadius z x y hx hy U U' ω ω' hGap hGap' hAgree
    change |V.re-V'.re| ≤ _
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (hC₀.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right A C) (by positivity))
      (hExp (min_le_right _ _) (div_nonneg hR₀ hρ.le)) (Real.exp_nonneg _) (by positivity)
  exact (hCell hρ hRadius z S hS hSball hSVolume (F U ω) (F U' ω') hM
    (hFar U ω hGap) (hFar U' ω' hGap') hLocal ψ hw hψ).trans_eq (by ring)

end FixedMass
