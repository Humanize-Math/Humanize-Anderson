import FixedMass.PhysicalEffectiveSourceCellLocality
import FixedMass.PhysicalJumpSourceCellMoments

/-! Locality of the ordinary jump source-cell statistic under simultaneous
local agreement of the pre-jump and post-jump potentials. -/

open Filter MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem continuous_physicalOrdinaryLastJumpKernel {Ω : Type*} [MeasurableSpace Ω]
    {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U₀ U₁ : ScreeningPotentialSection Ω) (p : Ω) :
    Continuous (fun z ↦ (physicalOrdinaryLastJumpKernel hm hρ ht U₀ U₁ (z,p)).re) := by
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let V (U : ScreeningPotentialSection Ω) := effectivePotential K (U.operator p)
  exact Complex.continuous_re.comp
    ((continuous_physicalHeatSmoothedKernel ht (V U₁)).sub (continuous_physicalHeatSmoothedKernel ht (V U₀)))

theorem physicalOrdinaryLastJumpSourceCell_eq_sub {Ω : Type*} [MeasurableSpace Ω]
    {m ρ t : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (ht : 0 < t)
    (U₀ U₁ : ScreeningPotentialSection Ω) (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) (ω : Ω) :
    let Q := physicalOrdinaryLastJumpKernel hm hρ ht U₀ U₁
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let V (U : ScreeningPotentialSection Ω) (p : (UnitTorus × UnitTorus) × Ω) :=
      (physicalHeatSmoothedKernel ht (effectivePotential K (U.operator p.2)) p.1).re
    physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ S ω =
      physicalKernelSourceCellPairing (V U₁) ψ S ω-physicalKernelSourceCellPairing (V U₀) ψ S ω := by
  intro Q K V
  have hC (U : ScreeningPotentialSection Ω) : Continuous (fun p ↦ ψ p*V U (p,ω)) :=
    ψ.continuous.mul (Complex.continuous_re.comp
      (continuous_physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω))))
  have hI (U : ScreeningPotentialSection Ω) :
      Integrable (fun p ↦ ψ p*V U (p,ω)) ((volume : Measure UnitTorus).prod volume) :=
    (hC U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [physicalKernelSourceCellPairing]
  rw [← integral_sub (hI U₁).integrableOn (hI U₀).integrableOn]
  congr 1
  funext p
  simp only [Q,physicalOrdinaryLastJumpKernel,Complex.sub_re,V,K,mul_sub]

set_option maxHeartbeats 1300000 in
theorem exists_physicalOrdinaryLastJumpSourceCell_locality {m δ α : ℝ}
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
      let Q := physicalOrdinaryLastJumpKernel hm hρ ht U₀ U₁
      |physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ S ω -
        physicalKernelSourceCellPairing (fun p ↦ (Q p).re) ψ S ω'| ≤ w*B*ρ^2*Real.exp (-(γ*(R/ρ))) := by
  obtain ⟨B,γ,hB,hγ,hLocal⟩ := exists_physicalEffectiveKernelSourceCell_locality hm hδ hα
  refine ⟨2*B,γ,by positivity,hγ,?_⟩
  intro Ω _ ρ R _ hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume U₀ U₁ ω ω' hGap hGap' hAgree ψ w hw hψ ht Q
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let A (U : ScreeningPotentialSection Ω) (p : Ω) :=
    physicalKernelSourceCellPairing (fun z ↦ (physicalHeatSmoothedKernel ht
      (effectivePotential K (U.operator z.2)) z.1).re) ψ S p
  let e := w*B*ρ^2*Real.exp (-(γ*(R/ρ)))
  have h (a : Bool) : |A (if a then U₁ else U₀) ω-A (if a then U₁ else U₀) ω'| ≤ e :=
    hLocal hρ hρ₁ hπ hTime hRadius z S hS hSball hSVolume _ _ _ _ (hGap a) (hGap' a) (hAgree a) ψ hw hψ
  have hD₀ : |A U₀ ω-A U₀ ω'| ≤ e := by simpa only [Bool.false_eq_true,if_false] using h false
  have hD₁ : |A U₁ ω-A U₁ ω'| ≤ e := by simpa only [if_true] using h true
  dsimp only [Q]
  rw [physicalOrdinaryLastJumpSourceCell_eq_sub,physicalOrdinaryLastJumpSourceCell_eq_sub]
  change |(A U₁ ω-A U₀ ω)-(A U₁ ω'-A U₀ ω')| ≤ _
  rw [show (A U₁ ω-A U₀ ω)-(A U₁ ω'-A U₀ ω') = (A U₁ ω-A U₁ ω')-(A U₀ ω-A U₀ ω') by ring]
  exact ((abs_sub _ _).trans (add_le_add hD₁ hD₀)).trans_eq (by dsimp only [e]; ring)

end FixedMass
