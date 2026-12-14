import FixedMass.PhysicalMarkedJumpSourceCell
import FixedMass.PhysicalKernelSourceCellLocality
import FixedMass.PhysicalHeatMarkedKernelUniformComparison
import FixedMass.PhysicalHeatKernelSpatialDecay

/-! The tested marked jump depends on the nearby physical inputs, up
to the exponential error at the fourth-order source-cell scale. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalMarkedLastJumpSourceCell_eq_sub {Ω : Type*} [MeasurableSpace Ω]
    {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U₀ U₁ : ScreeningPotentialSection Ω) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (ω : Ω) :
    let Q := physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let J (U : ScreeningPotentialSection Ω) (p : (UnitTorus × UnitTorus) × Ω) :=
      (physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator p.2)) p.1).re
    physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ S ω =
      physicalKernelSourceCellPairing (J U₁) ψ S ω-physicalKernelSourceCellPairing (J U₀) ψ S ω := by
  intro Q K J
  have hC (U : ScreeningPotentialSection Ω) : Continuous (fun p ↦ ψ p*J U (p,ω)) :=
    ψ.continuous.mul (Complex.continuous_re.comp
      (continuous_physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω))))
  have hI (U : ScreeningPotentialSection Ω) :
      Integrable (fun p ↦ ψ p*J U (p,ω)) ((volume : Measure UnitTorus).prod volume) :=
    (hC U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [physicalKernelSourceCellPairing]
  rw [← integral_sub (hI U₁).integrableOn (hI U₀).integrableOn]
  congr 1
  funext p
  simp only [Q,physicalMarkedLastJumpKernel,Complex.sub_re,J,K,mul_sub]

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedKernelSourceCell_locality {m δ α : ℝ}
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
          (fun p ↦ (physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator p.2)) p.1).re)
          ψ S ω-
        physicalKernelSourceCellPairing
          (fun p ↦ (physicalHeatSmoothedKernel ht (effectiveMarked K (U'.operator p.2)) p.1).re)
          ψ S ω'| ≤ w*B*ρ^4*Real.exp (-(γ*(R/ρ))) := by
  obtain ⟨A,γA,hA,hγA,hPoint⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨C,γC,hC,hγC,hNear⟩ := exists_physicalHeatSmoothedMarkedKernel_comparison_uniform hm hδ hα
  let γ := min γA γC
  have hγ : 0 < γ := lt_min hγA hγC
  obtain ⟨B,hB,hCell⟩ := exists_abs_physicalKernelSourceCellPairing_sub_le_of_near_exp hγ
  let M := max A C
  have hM : 0 ≤ M := hA.trans (le_max_left _ _)
  refine ⟨B*M,γ/(128*Real.pi),by positivity,by positivity,?_⟩
  intro Ω _ ρ R _ hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume U U' ω ω' hGap hGap' hAgree ψ w hw hψ K ht
  let F (V : ScreeningPotentialSection Ω) (p : Ω) : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨fun z ↦ (physicalHeatSmoothedKernel ht (effectiveMarked K (V.operator p)) z).re,
      Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht (effectiveMarked K (V.operator p)))⟩
  have hScale : (M*ρ^2)*ρ⁻¹^6 = M*ρ⁻¹^4 := by field_simp [hρ.ne']; ring
  have hExp {κ t : ℝ} (hκ : γ ≤ κ) (ht₀ : 0 ≤ t) :
      Real.exp (-κ*t) ≤ Real.exp (-(γ*t)) := by
    simpa only [neg_mul] using Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hκ) ht₀)
  have hR₀ : 0 ≤ R := by
    have h := (le_div_iff₀ (by positivity : 0 < 32*Real.pi)).1 (hρ.le.trans hRadius)
    simpa only [zero_mul] using h
  have hFar (V : ScreeningPotentialSection Ω) (p : Ω)
      (hGapV : physicalScreeningGapAt m hm hρ δ (V.operator p)) (x y : UnitTorus) :
      |F V p (x,y)| ≤ (M*ρ^2)*ρ⁻¹^6*Real.exp (-(γ*(dist x y/ρ))) := by
    rw [hScale]
    have hD : ‖physicalHeatSmoothedKernel ht (effectiveMarked K (V.operator p)) (x,y)‖ ≤
        A*ρ⁻¹^4*Real.exp (-γA*(dist x y/ρ)) := hPoint hρ hρ₁ hπ hTime V p hGapV x y
    refine (Complex.abs_re_le_norm _).trans (hD.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left A C) (by positivity))
      (hExp (min_le_left _ _) (div_nonneg dist_nonneg hρ.le)) (Real.exp_nonneg _) (by positivity)
  have hLocal (x y : UnitTorus) (hx : dist x z ≤ R/(32*Real.pi)) (hy : dist y z ≤ R/(32*Real.pi)) :
      |F U ω (x,y)-F U' ω' (x,y)| ≤ (M*ρ^2)*ρ⁻¹^6*Real.exp (-(γ*(R/ρ))) := by
    rw [hScale]
    let V := physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)) (x,y)
    let V' := physicalHeatSmoothedKernel ht (effectiveMarked K (U'.operator ω')) (x,y)
    have hC₀ : ‖V-V'‖ ≤ C*ρ⁻¹^4*Real.exp (-γC*(R/ρ)) :=
      hNear hρ hρ₁ hπ hTime hRadius z x y hx hy U U' ω ω' hGap hGap' hAgree
    change |V.re-V'.re| ≤ _
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (hC₀.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right A C) (by positivity))
      (hExp (min_le_right _ _) (div_nonneg hR₀ hρ.le)) (Real.exp_nonneg _) (by positivity)
  exact (hCell hρ hRadius z S hS hSball hSVolume (F U ω) (F U' ω') (by positivity)
    (hFar U ω hGap) (hFar U' ω' hGap') hLocal ψ hw hψ).trans_eq (by ring)

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedLastJumpSourceCell_locality {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      {ρ R : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (hρ : 0 < ρ), ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ρ ≤ R/(32*Real.pi) → ∀ (z : UnitTorus) (S : Set UnitTorus),
      MeasurableSet S → S ⊆ Metric.closedBall z (ρ/2) → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ (U₀ U₁ : ScreeningPotentialSection Ω) (ω ω' : Ω),
      (∀ a : Bool, physicalScreeningGapAt m hm hρ δ ((if a then U₁ else U₀).operator ω)) →
      (∀ a : Bool, physicalScreeningGapAt m hm hρ δ ((if a then U₁ else U₀).operator ω')) →
      (∀ a : Bool, ∀ᵐ v ∂(volume : Measure UnitTorus), v ∈ Metric.closedBall z R →
        (if a then U₁ else U₀).value (ω',v) = (if a then U₁ else U₀).value (ω,v)) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let Q := physicalMarkedLastJumpKernel hm hρ ht U₀ U₁
      |physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ S ω-
        physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ S ω'| ≤ w*B*ρ^4*Real.exp (-(γ*(R/ρ))) := by
  obtain ⟨B,γ,hB,hγ,hLocal⟩ := exists_physicalMarkedKernelSourceCell_locality hm hδ hα
  refine ⟨2*B,γ,by positivity,hγ,?_⟩
  intro Ω _ ρ R _ hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume U₀ U₁ ω ω' hGap hGap' hAgree ψ w hw hψ ht Q
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let A (U : ScreeningPotentialSection Ω) (p : Ω) :=
    physicalKernelSourceCellPairing (fun z ↦ (physicalHeatSmoothedKernel ht
      (effectiveMarked K (U.operator z.2)) z.1).re) ψ S p
  let e := w*B*ρ^4*Real.exp (-(γ*(R/ρ)))
  have h (a : Bool) : |A (if a then U₁ else U₀) ω-A (if a then U₁ else U₀) ω'| ≤ e :=
    hLocal hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume _ _ _ _ (hGap a) (hGap' a) (hAgree a) ψ hw hψ
  have hD₀ : |A U₀ ω-A U₀ ω'| ≤ e := by simpa only [Bool.false_eq_true,if_false] using h false
  have hD₁ : |A U₁ ω-A U₁ ω'| ≤ e := by simpa only [if_true] using h true
  dsimp only [Q]
  rw [physicalMarkedLastJumpSourceCell_eq_sub,physicalMarkedLastJumpSourceCell_eq_sub]
  change |(A U₁ ω-A U₀ ω)-(A U₁ ω'-A U₀ ω')| ≤ _
  rw [show (A U₁ ω-A U₀ ω)-(A U₁ ω'-A U₀ ω') = (A U₁ ω-A U₁ ω')-(A U₀ ω-A U₀ ω') by ring]
  exact ((abs_sub _ _).trans (add_le_add hD₁ hD₀)).trans_eq (by dsimp only [e]; ring)

end FixedMass
