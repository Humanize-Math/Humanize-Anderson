import FixedMass.PhysicalMixedCumulantIntegrability
import FixedMass.PhysicalMixedVZMoments
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.PhysicalInitialLinearNoise
import FixedMass.KernelVarianceIntegral

/-! The full relative mass of the microscopic Gaussian covariance on
the physical product law is its original unit constant-mode variance. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass InnerProductSpace Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem integral_physicalRelativePureNoiseCumulant_eq_coupling_sq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m r δ α B ε : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπ : 2*Real.pi*r ≤ 1) (hTime : 4*(α*r^2) ≤ 1)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (e : Fin 2 × Bool ≃ Fin 4) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
      ∘ physicalMixedSlotChoice (fun _ : Fin 2 ↦ true)
    (∫ z, physicalRelativeCumulant μ ht V e z) = (coupling strength ε : ℂ)^2 := by
  intro μ U hGap ht V
  let g := coupling strength ε
  let u := torusOperatorMode 1 (0 : Grid 4)
  let X (ω : Ω) : ℂ := (g*W.evaluate (torusConstantNoiseTest 1) ω : ℝ)
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hCard : 0 < Fintype.card (Fin 2) := by simp
  obtain ⟨hSlot,hFull,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hB hε hr₁ hπ hTime
    φ W strength counterterm L q (fun _ : Fin 2 ↦ true) hCard hGap
  have hI := physicalHeatCumulant_two_block_integrable_of_memLp (P := μ) ht V hSlot
  have hSta (a : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht V ((a + ·) ∘ z) = physicalHeatCumulant μ ht V z :=
    physicalMixedVZCumulant_translate_slots ht φ W m (r^2) hm (pow_pos hr 2) hB hε
      strength counterterm L q (physicalMixedSlotChoice (fun _ : Fin 2 ↦ true)) z a
  rw [physicalRelativeCumulant_two_integral_eq_full μ ht V e hFull hSta,
    integral_physicalHeatCumulant_two_eq_constant μ ht V hI]
  have hPull := measurePreserving_physicalScreeningProductLaw_fst P L q
  have hAE (i : Fin 2) :
      (fun p ↦ ⟪u,V i p u⟫_ℂ) =ᵐ[μ] X ∘ Prod.fst := by
    have h := hPull.quasiMeasurePreserving.ae (ae_constantMode_microscopicNoise_eq_whiteNoise φ W hε g)
    filter_upwards [h] with p hp
    exact hp
  rw [uvOrderedCumulant_congr_ae _ _ hAE,
    uvOrderedCumulant_comp_measurePreserving hPull (fun _ : Fin 2 ↦ X)
      (fun _ ↦ Complex.continuous_ofReal.measurable.comp ((W.measurable_evaluate _).const_mul g)),
    uvOrderedCumulant_two]
  have hMean : (∫ ω, X ω ∂P) = 0 := by
    simp only [X,integral_complex_ofReal,integral_const_mul,
      whiteNoise_terminalMean_eq_zero W,mul_zero,Complex.ofReal_zero]
  have hVar : (∫ ω, W.evaluate (torusConstantNoiseTest 1) ω *
      W.evaluate (torusConstantNoiseTest 1) ω ∂P) = 1 := by
    rw [W.integral_noise_product]
    exact torusConstantNoiseTest_inner_self
  rw [hMean,mul_zero,sub_zero]
  have hX (ω : Ω) : X ω * X ω = (((g^2)*(W.evaluate (torusConstantNoiseTest 1) ω *
      W.evaluate (torusConstantNoiseTest 1) ω) : ℝ) : ℂ) := by
    dsimp only [X]
    push_cast
    ring
  simp_rw [hX]
  rw [integral_complex_ofReal,integral_const_mul,hVar,mul_one,Complex.ofReal_pow]

end FixedMass
