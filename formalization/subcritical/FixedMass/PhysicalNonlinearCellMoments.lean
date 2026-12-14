import FixedMass.PhysicalNonlinearFlowMoments
import FixedMass.PhysicalNonlinearCellPairing
import FixedMass.PhysicalKernelSourceCellMoments
import FixedMass.PhysicalCoarseMeshAmplitude

/-! From the actual heat-weighted kernel envelope to the normalized
tested-cell coefficients of the nonlinear term in v9, §5.2. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_integral_physicalNonlinearFlowCellPairing_normalized_pow_le :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {t ρ r m α b w : ℝ} [Fact (0 < (1 : ℝ)/ρ)] (ht : 0 < t) (hρ : 0 < ρ) (hr : 0 < r)
      (hb : 0 ≤ b) (hw : 0 < w) (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f))
      (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus),
      MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^2)*w) →
      ∀ {M : ℝ} (hM : 0 ≤ M) {n : ℕ}, 0 < n →
      (∀ x y, Integrable (fun ω ↦ |physicalNonlinearFlowEnvelope ht m ρ α (V ω) x y|^n) P ∧
        (∫ ω, |physicalNonlinearFlowEnvelope ht m ρ α (V ω) x y|^n ∂P) ≤ M^n) →
      let Z (ω : Ω) := physicalNonlinearFlowCellPairing ht m ρ α V ψ S ω / ((ρ/r)^2*w)
      Integrable (fun ω ↦ |Z ω|^n) P ∧ (∫ ω, |Z ω|^n ∂P) ≤ (B₀*b*M)^n := by
  obtain ⟨B₀,hB₀,hCell⟩ := exists_integral_physicalKernelSourceCellPairing_normalized_pow_le
  refine ⟨B₀,hB₀,?_⟩
  intro Ω _ P _ t ρ r m α b w _ ht hρ hr hb hw V hV ψ S hS hSVolume hψ M hM n hn hMom
  exact hCell P hρ hr hb hw _ (measurable_physicalNonlinearFlowKernel ht m ρ α V hV)
    ψ S hS hSVolume hψ hM hn hMom

set_option maxHeartbeats 2600000 in
theorem exists_integral_screened_physicalNonlinearFlowCellPairing_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L ρ r z₀ : ℝ} [Fact (0 < (1 : ℝ)/ρ)],
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hρ : 0 < ρ), 0 < r → ρ ≤ 1/2 → 2*Real.pi*ρ ≤ 1 →
      4*(α*ρ^2) ≤ 1 → ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hρ δ (U.operator ω)) →
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let V := fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ → P (physicalRoughKernelGood ht ρ z V x)ᶜ ≤
        ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (ψ : C(UnitTorus × UnitTorus, ℝ)) (S : Set UnitTorus),
      MeasurableSet S → (volume : Measure UnitTorus).real S ≤ ρ^4 →
      ∀ {b w : ℝ}, 0 ≤ b → 0 < w → (∀ x ∈ S, ∀ y, ‖ψ (x,y)‖ ≤ (b/r^2)*w) →
      ∀ n : ℕ, let Z (ω : Ω) := physicalNonlinearFlowCellPairing ht m ρ α V ψ S ω / ((ρ/r)^2*w)
      Integrable (fun ω ↦ |Z ω|^n) P ∧
        (∫ ω, |Z ω|^n ∂P) ≤ (B*b*(2*z₀^2+4*C^2*(n : ℝ)/L))^n := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_physicalNonlinearFlowEnvelope_pow_le hm hδ hα hα' hc hA hz₁
  obtain ⟨B₀,hB₀,hCell⟩ := exists_integral_physicalNonlinearFlowCellPairing_normalized_pow_le
  refine ⟨B₀*B,C,by positivity,hC,?_⟩
  intro Ω _ P _ L ρ r z₀ _ hL hz₀ hzUpper hρ hr hHalf hπ hTime U hGap ht V hTail ψ S hS hSVolume b w hb hw hψ n Z
  by_cases hn : n = 0
  · simp [hn]
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    (U.measurable_effectiveAction m (ρ^2) hm (pow_pos hρ 2) f).fst
  let d := B*(2*z₀^2+4*C^2*(n : ℝ)/L)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  obtain ⟨hI,hLe⟩ := hCell P ht hρ hr hb hw V hV ψ S hS hSVolume hψ hd (Nat.pos_of_ne_zero hn)
    (fun x y ↦ hMom P hL hz₀ hzUpper hρ hHalf hπ hTime U hGap hTail x y n)
  exact ⟨hI,hLe.trans_eq (by dsimp only [d]; ring)⟩

end FixedMass
