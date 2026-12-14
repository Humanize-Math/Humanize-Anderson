import FixedMass.PhysicalMarkedJumpLocality
import FixedMass.PhysicalMarkedFlowCellLocality
import FixedMass.PhysicalHeatKernelCellAssembly
import FixedMass.PhysicalNonlinearTestPairing

/-! Weighted cells of the static marked operator at the starting radius
of the marked concentration argument in §6. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalMarkedStateCellPairingUnitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def physicalMarkedStateCellPairing {Ω : Type*} [MeasurableSpace Ω] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) : Ω → ℝ :=
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  physicalFullKernelCellPairing ht (fun p => effectiveMarked K (U.operator p)) ψ S

theorem measurable_physicalMarkedStateCellPairing {Ω : Type*} [MeasurableSpace Ω] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U : ScreeningPotentialSection Ω)
    (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus) :
    Measurable (physicalMarkedStateCellPairing hm hρ hα U ψ S) :=
  measurable_physicalFullKernelCellPairing _ _ (fun f =>
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).snd.fst) ψ S

set_option maxHeartbeats 1300000 in
theorem exists_abs_physicalMarkedStateCellPairing_le {m δ α : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ B ≥ 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {ρ : ℝ} (hρ : 0 < ρ),
      ρ ≤ 1 → 2*Real.pi*ρ ≤ 1 → 4*(α*ρ^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω) (p : Ω),
      physicalScreeningGapAt m hm hρ δ (U.operator p) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus), MeasurableSet S →
      (volume : Measure UnitTorus).real S ≤ ρ^4 → ∀ {w : ℝ}, 0 ≤ w →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ w) →
      |physicalMarkedStateCellPairing hm hρ hα U ψ S p| ≤ w*B*ρ^4 := by
  obtain ⟨D,γ,hD,hγ,hDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨C,hC,hCell⟩ := exists_abs_physicalWeighted_sourceCell_le hγ
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro Ω _ ρ hρ hOne hπ hTime U p hGap ψ S hS hSVolume w hw hψ
  let ht := mul_pos hα (sq_pos_of_pos hρ)
  let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
  let J := effectiveMarked K (U.operator p)
  let F : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨fun z => (physicalHeatSmoothedKernel ht J z).re,
      Complex.continuous_re.comp (continuous_physicalHeatSmoothedKernel ht J)⟩
  have hPoint (x : UnitTorus) (_ : x ∈ S) (y : UnitTorus) :
      ρ^4*|F (x,y)| ≤ D*Real.exp (-(γ*(dist x y/ρ))) := by
    change ρ^4*|(physicalHeatSmoothedKernel ht J (x,y)).re| ≤ _
    have h₀ := (Complex.abs_re_le_norm (physicalHeatSmoothedKernel ht J (x,y))).trans
      (hDecay hρ hOne hπ hTime U p hGap x y)
    refine (mul_le_mul_of_nonneg_left h₀ (pow_nonneg hρ.le _)).trans_eq ?_
    rw [neg_mul]
    field_simp [hρ.ne'] <;> ring
  exact (hCell hρ hD hw S hS hSVolume ψ F hψ
    (fun x hx y => by simpa only [neg_mul] using hPoint x hx y)).trans_eq (by ring)

theorem physicalMarkedStateCellPairing_residualTensor_univ_eq
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {m ρ α : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hα : 0 < α) (U : ScreeningPotentialSection Ω) (p : Ω)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, α*ρ^2 ≤ s i) (ht : ∀ i, α*ρ^2 ≤ t i) :
    let hτ := mul_pos hα (sq_pos_of_pos hρ)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    physicalMarkedStateCellPairing hm hρ hα U (physicalResidualTensorTest a f k s t (α*ρ^2)) univ p =
      physicalMixedHeatTensorFunctional a f k s t (fun i => hτ.le.trans (hs i))
        (fun i => hτ.le.trans (ht i)) (effectiveMarked K (U.operator p)) := by
  intro hτ K
  rw [physicalMarkedStateCellPairing,physicalFullKernelCellPairing_residualTensor_eq_operator hτ _ a f k s t hs ht,
    physicalMixedHeatTensorFunctional_apply]

end FixedMass
