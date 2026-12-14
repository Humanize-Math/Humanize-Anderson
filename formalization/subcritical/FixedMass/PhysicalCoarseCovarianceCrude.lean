import FixedMass.PhysicalOrdinaryMarkedCrude
import FixedMass.PhysicalCoarseStripVariance

/-! The two-point crude bound used in the §5.1 variance calculation.
It is supplied by the actual §4.1 cumulant estimate. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_coarseRelativeCovariance_weighted_bound_of_rough
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r L : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ L → r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun p ↦ effectivePotential K (U.operator p)
      let z := roughThreshold strength L k₀
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z V x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) →
      let Cov := physicalRelativeCumulant μ ht (fun _ ↦ V) coarseCovarianceOrder
      (∫ z, uvScaledExteriorWeight r 8 z * ‖Cov z‖) ≤
        C * (1 + Real.log L) ^ (2*k₀+20) * (strength * L ^ (-1 / 2 : ℝ)) ^ 2 ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ z, ‖Cov z‖ ≤ D := by
  obtain ⟨C,L₀,hC,hL₀,hCrude⟩ := exists_physicalOrdinaryCumulantNorm_polylog_of_rough (P := P)
    hm hδ hα hA hc hstrength hk₀ (k := 2) (by decide) coarseCovarianceOrder
  obtain ⟨D,γ,hD,hγ,hDecay⟩ := exists_physicalRelativeScreenedCumulant_global_decay (P := P)
    hm hδ hα hA coarseCovarianceOrder
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r L hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach
    μ U K ht V z hGap hTail Cov
  have h := hCrude φ W hBclamp hε hr hL hr₁ hπr hTime counterterm q hReach hGap hTail
  refine ⟨?_,D/(r^6)^2,by positivity,?_⟩
  · simpa only [ordinaryCumulantNorm,scaledCumulantNorm,
      show (4 : ℤ)-2*((2 : ℕ) : ℤ) = 0 by decide,zpow_zero,one_mul,
      show (4 : ℕ)*(2*2-1)+8 = 20 by decide,Nat.add_assoc] using h
  · intro y
    have hFar := hDecay φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q hReach (fun _ ↦ false) y hGap
    have hExp : Real.exp (-γ*(uvVertexDiameter (Fin.cons 0 y)/r)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg (uvVertexDiameter_nonneg _) hr.le))
    have h' : ‖Cov y‖ ≤ D * Real.exp (-γ*(uvVertexDiameter (Fin.cons 0 y)/r)) / (r^6)^2 := by
      simpa only [Cov,Bool.false_eq_true,if_false,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hFar
    exact h'.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hD hExp) (sq_nonneg _))

end FixedMass
