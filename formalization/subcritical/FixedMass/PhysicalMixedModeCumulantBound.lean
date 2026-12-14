import FixedMass.PhysicalMixedCumulantIntegrability
import FixedMass.PhysicalMixedCumulantWeightedOrder

/-! Fixed Fourier matrix cumulants of the normalized, actual mixed V/Z slots. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedModeCumulantBound_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem integral_norm_le_weighted_relative {ell : ℕ} {r : ℝ} (hr : 0 < r)
    (F : (Fin ell → UnitTorus) → ℂ) (hF : Measurable F)
    (hWeight : Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖F z‖)) :
    (∫ z, ‖F z‖) ≤ ∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖ := by
  have h (z : Fin ell → UnitTorus) : ‖F z‖ ≤ uvScaledExteriorWeight r 8 z * ‖F z‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (uvScaledExteriorWeight_one_le hr 8 z)
  have hI : Integrable (fun z ↦ ‖F z‖) :=
    hWeight.mono' hF.norm.aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact h z)
  exact integral_mono hI hWeight h

theorem integral_firstRelativeMoment_le_weighted {ell : ℕ} {r : ℝ} (hr : 0 < r)
    (F : (Fin ell → UnitTorus) → ℂ) (hF : Measurable F)
    (hWeight : Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖F z‖)) :
    Integrable (fun z ↦ ‖F z‖ * ∑ j : Fin ell, ‖z j‖) ∧
      (∫ z, ‖F z‖ * ∑ j : Fin ell, ‖z j‖) ≤ (ell : ℝ) * r *
        ∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖ := by
  have hDom (z : Fin ell → UnitTorus) :
      ‖F z‖ * (∑ j : Fin ell, ‖z j‖) ≤ ((ell : ℝ)*r) * (uvScaledExteriorWeight r 8 z * ‖F z‖) := by
    let d := uvVertexDiameter (Fin.cons 0 z)
    have hd : 0 ≤ d := uvVertexDiameter_nonneg _
    have hD (j : Fin ell) : ‖z j‖ ≤ d := by
      rw [← dist_zero_right]
      change dist (z j) 0 ≤ uvVertexDiameter (Fin.cons 0 z)
      unfold uvVertexDiameter
      simpa only [Fin.cons_zero, Fin.cons_succ] using Finset.le_sup'
        (fun p : Fin (ell + 1) × Fin (ell + 1) ↦
          dist (Fin.cons (α := fun _ ↦ UnitTorus) 0 z p.1) (Fin.cons (α := fun _ ↦ UnitTorus) 0 z p.2))
        (Finset.mem_univ (j.succ,0))
    have hW : d/r ≤ uvScaledExteriorWeight r 8 z := by
      change d/r ≤ (1+d/r)^8
      have hB : 1 ≤ 1+d/r := le_add_of_nonneg_right (div_nonneg hd hr.le)
      exact (le_add_of_nonneg_left zero_le_one).trans
        ((pow_one (1+d/r)).symm.le.trans (pow_le_pow_right₀ hB (by norm_num : 1 ≤ (8 : ℕ))))
    have hEach (j : Fin ell) : ‖z j‖ ≤ r * uvScaledExteriorWeight r 8 z :=
      (hD j).trans (by simpa only [mul_comm] using (div_le_iff₀ hr).mp hW)
    calc
      _ ≤ ‖F z‖ * ∑ _j : Fin ell, r * uvScaledExteriorWeight r 8 z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hEach j) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hD := hWeight.const_mul ((ell : ℝ) * r)
  have hI : Integrable (fun z ↦ ‖F z‖ * ∑ j : Fin ell, ‖z j‖) :=
    hD.mono' (hF.norm.mul
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).norm)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
        exact hDom z)
  refine ⟨hI,(integral_mono hI hD hDom).trans_eq ?_⟩
  rw [integral_const_mul]

set_option maxHeartbeats 1500000 in
theorem exists_normalized_physicalMixedModeCumulant_polylog_of_rough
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
      let g := coupling strength ε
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
      ∀ k l : I → Grid 4,
      ‖uvOrderedCumulant μ (fun i p ↦ (g : ℂ)⁻¹ * torusOperatorKernelCoeff (V i p) (k i) (l i))‖ ≤
        ‖(∏ i, conj (torusHeatSymbol 1 (α*r^2) (k i)) * torusHeatSymbol 1 (α*r^2) (l i))⁻¹‖ *
          (C * (1 + Real.log L) ^ (Fintype.card I * k₀ + 4 * ell + 8) * r^(2*Fintype.card I-4)) := by
  have hCard₀ : 0 < Fintype.card I := by omega
  obtain ⟨C,L₀,hC,hL₀,hBound⟩ := exists_physicalRelativeMixedCumulant_weighted_polylog_of_rough
    (P := P) hm hδ hα hα₁ hA hc hstrength hk₀ hCard e isNoise
  refine ⟨C,L₀,hC,hL₀,?_⟩
  intro n φ W Bclamp ε r hBclamp hε hr hL hr₁ hπr hTime counterterm q hg hReach
    L g μ U K ht V z hGap hTail k l
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hV (i : I) (f : UnitTorusL2) : Measurable (fun p ↦ V i p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hBclamp strength ε counterterm q
      (physicalMixedSlotChoice isNoise i) f
  obtain ⟨hLp,hI,hWeight⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hBclamp hε hr₁ hπr hTime
    φ W strength counterterm L q isNoise hCard₀ hGap
  have hS (a : UnitTorus) (z : I × Bool → UnitTorus) :
      physicalHeatCumulant μ ht V ((a + ·) ∘ z) = physicalHeatCumulant μ ht V z :=
    physicalMixedVZCumulant_translate_slots ht φ W m (r^2) hm (pow_pos hr 2) hBclamp hε
      strength counterterm L q (physicalMixedSlotChoice isNoise) z a
  have h := norm_uvOrderedCumulant_physicalHeatMode_le_relative ht V k l e hLp hI hS
  have hF := measurable_physicalRelativeCumulant μ ht V e hV
  have hB := (integral_norm_le_weighted_relative hr _ hF (hWeight e)).trans
    (hBound φ W hBclamp hε hr hL hr₁ hπr hTime counterterm q hg hReach hGap hTail)
  have hg₀ : 0 < g := div_pos hstrength (Real.sqrt_pos.2 (zero_lt_one.trans_le (hL₀.trans hL)))
  rw [uvOrderedCumulant_mul_slots,Finset.prod_const,Finset.card_univ,norm_mul,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg hg₀.le]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))) (pow_nonneg (inv_nonneg.mpr hg₀.le) _)).trans_eq ?_
  let k₁ := Fintype.card I
  let H := ‖(∏ i, conj (torusHeatSymbol 1 (α*r^2) (k i)) * torusHeatSymbol 1 (α*r^2) (l i))⁻¹‖
  let M := C * (1 + Real.log L) ^ (k₁*k₀ + 4*ell + 8)
  let R := r^(2*k₁-4)
  change g⁻¹^k₁ * (H * (M * |g|^k₁ * R)) = H * (M * R)
  have hgCancel : g⁻¹^k₁ * g^k₁ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hg₀.ne', one_pow]
  calc
    _ = (g⁻¹^k₁ * g^k₁) * (H * (M * R)) := by rw [abs_of_nonneg hg₀.le]; ac_rfl
    _ = _ := by rw [hgCancel, one_mul]

end FixedMass
