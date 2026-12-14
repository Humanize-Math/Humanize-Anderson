import FixedMass.PhysicalRelativeCumulantDecay
import FixedMass.PhysicalCumulantNear
import FixedMass.PhysicalCumulantMeasurability

/-! Weighted crude bound for the actual screened cumulants, v9, §4.1.
The near bound uses local rough moments. The far bound uses the regional
Poisson and white-noise laws, with constants uniform in the path length. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem exists_physicalRelativeScreenedCumulant_weighted_crude
    {m δ α A : ℝ} {ell : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hA : 0 ≤ A)
    (hCard : 0 < Fintype.card I) (e : I × Bool ≃ Fin (ell + 1)) :
    ∃ D C γ : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp ε r b T : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → 0 ≤ b → 0 ≤ T →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      ∀ (marked : I → Bool),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := fun j p ↦ if marked j then effectiveMarked K (U.operator p) else effectivePotential K (U.operator p)
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ a : UnitTorus, Integrable (fun p ↦ physicalRoughKernelSupremum ht r
        (effectivePotential K (U.operator p)) a ^ Fintype.card I) μ) →
      (∀ a : UnitTorus, (∫ p, physicalRoughKernelSupremum ht r
        (effectivePotential K (U.operator p)) a ^ Fintype.card I ∂μ) ≤ b ^ Fintype.card I) →
      (∏ j, if marked j then r ^ 4 else r ^ 6) / r ^ (4 * ell) *
        (∫ z, uvScaledExteriorWeight r 8 z * ‖physicalRelativeCumulant μ ht V e z‖) ≤
        (16 : ℝ) ^ ell * T ^ (4 * ell) * (1 + 2 * T)^8 *
          (cumulantWeightSum I * ∏ j, if marked j then D else b) + C * Real.exp (-(γ * T / 4)) := by
  obtain ⟨B,γ,hB,hγ,hDecay⟩ := exists_physicalRelativeScreenedCumulant_global_decay
    (P := P) hm hδ hα hA e
  obtain ⟨D,γJ,hD,hγJ,hMarkedDecay⟩ := exists_physicalHeatSmoothedMarkedKernel_exponential_decay hm hδ hα
  obtain ⟨C,hC,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hγ ell
  refine ⟨D,C * B,γ,hD,mul_nonneg hC hB,hγ,?_⟩
  intro n φ W Bclamp ε r b T hBclamp hε hr hr₁ hπr hTime hb hT strength counterterm L q hPad
    marked μ U K ht V hGap hInt hMoment
  let F := physicalRelativeCumulant μ ht V e
  let s (j : I) := if marked j then r ^ 4 else r ^ 6
  let d := ∏ j, s j
  let a (j : I) := if marked j then D * r⁻¹ ^ 4 else r⁻¹ ^ 6 * b
  let M := cumulantWeightSum I * ∏ j, if marked j then D else b
  have hd : 0 < d := Finset.prod_pos fun i _ ↦ by dsimp only [s]; split <;> positivity
  have hM : 0 ≤ M := mul_nonneg (cumulantWeightSum_nonneg I)
    (Finset.prod_nonneg fun i _ ↦ by split <;> assumption)
  have hF : Measurable F := by
    apply measurable_physicalRelativeCumulant
    intro j f
    cases h : marked j
    · simpa only [V,h,Bool.false_eq_true,if_false] using measurable_effectivePotential_total_apply
        U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable m (r^2) hm (pow_pos hr 2) f
    · simpa only [V,h,if_true] using measurable_effectiveMarked_total_apply
        U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable m (r^2) hm (pow_pos hr 2) f
  have hJ : ∀ᵐ p ∂μ, ∀ x y, ‖physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator p)) (x,y)‖ ≤
      D * r⁻¹ ^ 4 := hGap.mono fun p hp x y ↦ by
    refine (hMarkedDecay hr hr₁ hπr hTime U p hp x y).trans ?_
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγJ.le) (div_nonneg dist_nonneg hr.le)))
  have hNear (z : Fin ell → UnitTorus) : ‖F z‖ ≤ cumulantWeightSum I * ∏ j, a j := by
    have hV : V = fun j ↦ if marked j then (fun p ↦ effectiveMarked K (U.operator p))
        else fun p ↦ effectivePotential K (U.operator p) := by
      funext j p
      cases h : marked j <;> simp [V,h]
    dsimp only [F]
    rw [physicalRelativeCumulant,hV]
    exact norm_physicalScreenedCumulant_le_of_rough_moments μ hm hr hα hD hb hCard U marked
      (Fin.cons 0 z ∘ e) hInt hMoment hJ
  have hSA (j : I) : s j * a j = if marked j then D else b := by
    cases h : marked j <;> simp only [s,a,h,if_true,Bool.false_eq_true,if_false] <;> field_simp [hr.ne']
  have hNear' (z : Fin ell → UnitTorus) : ‖(d : ℂ) * F z‖ ≤ M := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    refine (mul_le_mul_of_nonneg_left (hNear z) hd.le).trans_eq ?_
    dsimp only [d,M]
    rw [← mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ hSA j
  have hFar' (z : Fin ell → UnitTorus) : ‖(d : ℂ) * F z‖ ≤
      B * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r))) := by
    have h := hDecay φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q hPad marked z hGap
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,mul_comm]
    exact (le_div_iff₀ hd).mp (by simpa only [F,d,s,neg_mul] using h)
  have hi := hIntegral hr hT hM hB (fun z ↦ (d : ℂ) * F z) (measurable_const.mul hF) hNear' hFar'
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le] at hi
  have hIntEq : (∫ z, uvScaledExteriorWeight r 8 z * (d * ‖F z‖)) =
      d * (∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm (uvScaledExteriorWeight r 8 z) d ‖F z‖)
  rw [hIntEq] at hi
  have hR : 0 < r ^ (4 * ell) := pow_pos hr _
  change d / r ^ (4 * ell) * (∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖) ≤
    (16 : ℝ) ^ ell * T ^ (4 * ell) * (1 + 2 * T)^8 * M + C * B * Real.exp (-(γ * T / 4))
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hR).2 (hi.trans_eq (mul_comm _ _))

end FixedMass
