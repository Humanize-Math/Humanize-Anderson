import FixedMass.PhysicalMixedRelativeCumulant
import FixedMass.PhysicalUniformRoughMoments
import FixedMass.CumulantLogCutoff

/-! The terminal mixed bound with an explicit logarithmic factor and
the spatial homogeneity (r^{2k-4}). -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedCumulantWeightedOrder_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem coupling_logCutoff_rpow {ε : ℝ} (hL : 0 ≤ logCutoff ε) (strength : ℝ) :
    coupling strength ε = strength * (logCutoff ε)^(-1/2 : ℝ) := by
  rw [coupling, div_eq_mul_inv, Real.sqrt_eq_rpow, show (-1/2 : ℝ) = -(1/2) by ring,
    Real.rpow_neg hL]

set_option maxHeartbeats 1500000 in
theorem exists_physicalRelativeMixedCumulant_weighted_polylog_of_rough
    {m δ α A c strength : ℝ} {ell k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hk₀ : 1 ≤ k₀) (hCard : 2 ≤ Fintype.card I)
    (e : I × Bool ≃ Fin (ell + 1)) (isNoise : I → Bool) :
    ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      L₀ ≤ logCutoff ε → r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      ∀ (counterterm : ℝ) (q : Fin n → ScreeningRadius),
      |coupling strength ε| ≤ 1 → screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      let L := logCutoff ε
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε counterterm q
        ∘ physicalMixedSlotChoice isNoise
      let z := roughThreshold strength L k₀
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) →
      (∫ x, uvScaledExteriorWeight r 8 x * ‖physicalRelativeCumulant μ ht V e x‖) ≤
        C * (1 + Real.log L) ^ (Fintype.card I * k₀ + 4 * ell + 8) *
          |coupling strength ε| ^ Fintype.card I * r^(2*Fintype.card I-4) := by
  let k := Fintype.card I
  have hk : 0 < k := by dsimp only [k]; omega
  obtain ⟨Bz,D,γ,hBz,hD,hγ,hCrude⟩ := exists_physicalRelativeMixedCumulant_weighted_crude
    (P := P) hm hδ hα hα₁ hA hCard e
  obtain ⟨L₀,hL₀,hMom⟩ := exists_screenedRoughKernelSupremum_moment_uniform
    hm hδ hα hc hstrength hk₀ hk
  let M := cumulantWeightSum I * (max 2 Bz / 2)^k
  have hM : 0 ≤ M := mul_nonneg (cumulantWeightSum_nonneg I) (pow_nonneg
    (div_nonneg (hBz.trans (le_max_right _ _)) (by norm_num)) _)
  obtain ⟨C,hC,hCut⟩ := exists_cumulant_log_split_bound hγ hstrength hM hD ell k k₀
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hL hr₁ hπr hTime counterterm q hg hReach
    L μ U K ht V z hGap hTail
  have hL₁ : 1 ≤ L := hL₀.trans hL
  let p := 1 + Real.log L
  let g := coupling strength ε
  have hp : 1 ≤ p := le_add_of_nonneg_right (Real.log_nonneg hL₁)
  have hG : g = strength * L^(-1/2 : ℝ) := coupling_logCutoff_rpow (by linarith only [hL₁]) strength
  have hG₀ : 0 ≤ g := by rw [hG]; exact mul_nonneg hstrength.le (Real.rpow_nonneg (by linarith only [hL₁]) _)
  have hZ : z = g * p^k₀ := by change _ = _; dsimp only [z,roughThreshold,p]; rw [hG]
  obtain ⟨T,hT,hCutT⟩ := hCut hL₁
  let Bv := 2*p^k₀
  have hBv : 0 ≤ Bv := mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hp) _)
  have hBvEq : Bv * |g| = 2*z := by rw [hZ,abs_of_nonneg hG₀]; dsimp only [Bv]; ring
  have hMom' := hMom μ hL hr hr₁ hπr hTime U hGap hTail
  have h := hCrude φ W hBclamp hε hr hr₁ hπr hTime hBv hT strength counterterm L q hg hReach isNoise hGap
    (fun x ↦ (hMom' x).1) (fun x ↦ by change _ ≤ (Bv*|g|)^k; rw [hBvEq]; exact (hMom' x).2)
  have hpPow : 1 ≤ p^k₀ := one_le_pow₀ hp
  have hMax : max Bv Bz ≤ max 2 Bz * p^k₀ := max_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (zero_le_one.trans hp) _))
    ((le_max_right _ _).trans (le_mul_of_one_le_right (hBz.trans (le_max_right _ _)) hpPow))
  have hCoeff : cumulantWeightSum I * (max Bv Bz)^k * |g|^k ≤ M * (2*z)^k := by
    rw [abs_of_nonneg hG₀, hZ]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hBv.trans (le_max_left _ _)) hMax k) (cumulantWeightSum_nonneg I))
      (pow_nonneg hG₀ _)).trans_eq ?_
    simp only [M, mul_pow, div_pow]
    have hTwo : (2 : ℝ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hTwo]
    ring
  have hR : 0 ≤ r^(2*Fintype.card I-4) := pow_nonneg hr.le _
  change _ ≤ C * p^(k*k₀+4*ell+8) * |g|^k * r^(2*Fintype.card I-4)
  refine h.trans ((mul_le_mul_of_nonneg_left ?_ hR).trans_eq (mul_comm _ _))
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hCoeff ?_) _).trans ?_
  · positivity
  · rw [abs_of_nonneg hG₀,hG]
    exact hCutT

end FixedMass
