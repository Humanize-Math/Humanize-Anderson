import FixedMass.PhysicalHeatDomainApproximation
import FixedMass.PhysicalHeatVectorWeighted

/-! Weighted positive-time difference probes approximate the result
of applying the unbounded regularized free operator to a heat vector.
The error decreases as the difference step decreases, while the
weighted norm increases by the reciprocal factor. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem restrictedTorusL2_univ (u : UnitTorusL2) :
    restrictedTorusL2 univ MeasurableSet.univ u = u := by
  have h : ⇑(restrictedTorusL2 univ MeasurableSet.univ u) =ᵐ[(volume : Measure UnitTorus)]
      univ.indicator u := MemLp.coeFn_toLp _
  apply Lp.ext
  simpa only [indicator_univ] using h

theorem norm_le_radially_weighted {r κ : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hκ : 0 ≤ κ)
    (x : UnitTorus) (u : UnitTorusL2) :
    ‖u‖ ≤ ‖torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ)) u‖ := by
  have h := norm_restricted_le_of_exponentialWeight (screeningDistanceWeight x r κ)
    (E := univ) MeasurableSet.univ (a := 0)
    (fun z _ ↦ (by positivity : 0 ≤ (κ/r)*(2*dist z x/3)).trans
      (screeningDistanceWeight_bounds x z hr hr₁ hκ).1) u
  simpa only [restrictedTorusL2_univ,neg_zero,Real.exp_zero,one_mul] using h

theorem norm_weighted_restrictedTorusL2_le (χ : C(UnitTorus, ℂ))
    (S : Set UnitTorus) (hS : MeasurableSet S) (u : UnitTorusL2) :
    ‖torusMultiplication χ (restrictedTorusL2 S hS u)‖ ≤ ‖torusMultiplication χ u‖ := by
  have hu : ⇑(restrictedTorusL2 S hS u) =ᵐ[(volume : Measure UnitTorus)] S.indicator u :=
    MemLp.coeFn_toLp _
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hu,torusMultiplication_coe χ (restrictedTorusL2 S hS u),torusMultiplication_coe χ u]
    with z hz h₁ h₂
  rw [h₁,h₂,hz]
  by_cases h : z ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_not_mem h,mul_zero,norm_zero]
    exact norm_nonneg _

theorem exists_regularizedHeatDifference_estimates {m α κ C : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hκ : 0 ≤ κ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 →
      (∀ (x : UnitTorus) (u : UnitTorusL2),
        let W := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
        ‖W (freeCorrection m (r ^ 2) hm (pow_pos hr 2) u)‖ ≤ (C / r ^ 2) * ‖W u‖) →
      ∀ (x : UnitTorus) (a : ℝ), 0 ≤ a →
      let t := α * r ^ 2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hh := mul_pos ht (Real.exp_pos (-a))
      let F := regularizedHeatDifference m (r ^ 2) hm (pow_pos hr 2) ht hh x
      let G := regularizedFree m (r ^ 2) hm (pow_pos hr 2) (physicalHeatDomain ht x)
      let W := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
      ‖W F‖ ≤ D * r⁻¹ ^ 4 * Real.exp a ∧
      ‖G - F‖ ≤ D * r⁻¹ ^ 4 * Real.exp (-a) ∧
      ‖G‖ ≤ D * r⁻¹ ^ 4 ∧ ‖F‖ ≤ D * r⁻¹ ^ 4 := by
  obtain ⟨H,hH,hHeat⟩ :=
    exists_norm_weighted_restricted_physicalHeatVector_le_interval (β := 2*α) hα hκ
  obtain ⟨A,hA,hHeatNorm⟩ := exists_physicalHeatVector_norm_le_inverse
  let B := H * (m + C + 2/α)
  let E := 32*A/α^2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨B+2*E,by positivity,?_⟩
  intro r hr hr₁ hTime hCorr x a ha t ht hh F G W
  change 4*t ≤ 1 at hTime
  have htPos : 0 < t := ht
  have hMass (b : ℝ) (hb : 0 ≤ b) :
      let hh' := mul_pos ht (Real.exp_pos (-b))
      ‖W (regularizedHeatDifference m (r ^ 2) hm (pow_pos hr 2) ht hh' x)‖ ≤
        B * r⁻¹ ^ 4 * Real.exp b := by
    intro hh'
    let h := t * Real.exp (-b)
    have hPos : 0 < h := hh'
    have hBound : h ≤ t := mul_le_of_le_one_right ht.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))
    have ht₁ : 2*t ≤ 1 := by linarith only [hTime, htPos]
    have hUpper : h+t ≤ (2*α)*r^2 := by change h+t ≤ (2*α)*r^2; linarith only [hBound, show t = α * r ^ 2 from rfl]
    have hh₁ : 2*(h+t) ≤ 1 := by linarith only [hTime,hBound]
    have hFirst : ‖W (physicalHeatVector ht x)‖ ≤ H * r⁻¹ ^ 2 := by
      have h := hHeat hr ht hr₁ ht₁ le_rfl (by nlinarith only [ht, show t = α * r ^ 2 from rfl])
        x univ MeasurableSet.univ
      simpa only [restrictedTorusL2_univ] using h
    have hSecond : ‖W (physicalHeatVector (add_pos hh' ht) x)‖ ≤ H * r⁻¹ ^ 2 := by
      have h := hHeat hr (add_pos hh' ht) hr₁ hh₁ (by exact le_add_of_nonneg_left hPos.le)
        hUpper x univ MeasurableSet.univ
      simpa only [restrictedTorusL2_univ] using h
    have h₁ : ‖W ((m : ℂ) • physicalHeatVector ht x)‖ ≤ m * (H * r⁻¹ ^ 2) := by
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hm.le]
      exact mul_le_mul_of_nonneg_left hFirst hm.le
    have h₂ : ‖W (physicalHeatDifference ht hh' x)‖ ≤ h⁻¹ * (2*(H*r⁻¹^2)) := by
      unfold physicalHeatDifference
      rw [map_smul,map_sub,norm_smul,← Complex.ofReal_inv,Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add hFirst hSecond).trans_eq (by ring))) (inv_nonneg.mpr hPos.le)
    have h₃ : ‖W (freeCorrection m (r^2) hm (pow_pos hr 2) (physicalHeatVector ht x))‖ ≤
        (C/r^2) * (H*r⁻¹^2) :=
      (hCorr x _).trans (mul_le_mul_of_nonneg_left hFirst (by positivity))
    have hrinv := (one_le_inv₀ hr).2 hr₁
    have hd : 1 ≤ r⁻¹^2 * Real.exp b :=
      one_le_mul_of_one_le_of_one_le (by nlinarith only [hrinv, sq_nonneg (r⁻¹ - 1)])
        (Real.one_le_exp_iff.mpr hb)
    have hD₁ : m * (H * r⁻¹ ^ 2) ≤ m * (H * r⁻¹ ^ 2) * (r⁻¹^2 * Real.exp b) :=
      le_mul_of_one_le_right (by positivity) hd
    have hD₂ : (C/r^2) * (H*r⁻¹^2) ≤ (C/r^2) * (H*r⁻¹^2) * Real.exp b :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hb)
    unfold regularizedHeatDifference
    rw [map_add,map_add]
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans ?_
    refine (add_le_add (add_le_add hD₁ (le_refl _)) hD₂).trans_eq ?_
    dsimp only [B,h,t]
    rw [mul_inv_rev,Real.exp_neg,inv_inv]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  have hErr (b : ℝ) :
      let hh' := mul_pos ht (Real.exp_pos (-b))
      ‖G - regularizedHeatDifference m (r ^ 2) hm (pow_pos hr 2) ht hh' x‖ ≤
        E * r⁻¹ ^ 4 * Real.exp (-b) := by
    intro hh'
    have h := norm_regularizedFree_physicalHeatDomain_sub_difference hm (pow_pos hr 2) ht hh' x
    have ht₁ : t/2 ≤ 1 := by linarith only [hTime,htPos]
    refine h.trans ((mul_le_mul_of_nonneg_left (hHeatNorm (half_pos ht) ht₁ x) (by positivity)).trans_eq ?_)
    dsimp only [E,t]
    field_simp [hα.ne',hr.ne']
    <;> ring
  have hG : ‖G‖ ≤ (B+E)*r⁻¹^4 := by
    let F₀ := regularizedHeatDifference m (r ^ 2) hm (pow_pos hr 2) ht (mul_pos ht (Real.exp_pos (-0))) x
    have h₁ : ‖G - F₀‖ ≤ E*r⁻¹^4 := by
      simpa only [F₀,neg_zero,Real.exp_zero,mul_one] using hErr 0
    have h₂ : ‖F₀‖ ≤ B*r⁻¹^4 :=
      (norm_le_radially_weighted hr hr₁ hκ x F₀).trans (by
        simpa only [F₀,Real.exp_zero,mul_one] using hMass 0 le_rfl)
    rw [← sub_add_cancel G F₀]
    exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)
  have hF : ‖F‖ ≤ (B+2*E)*r⁻¹^4 := by
    have h₁ : ‖F-G‖ ≤ E*r⁻¹^4 := by
      rw [norm_sub_rev]
      exact (hErr a).trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))
    simpa only [sub_add_cancel,show (B+2*E)*r⁻¹^4 = E*r⁻¹^4 + (B+E)*r⁻¹^4 by ring] using
      (norm_add_le (F-G) G).trans (add_le_add h₁ hG)
  exact ⟨(hMass a ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hE]) (by positivity)) (Real.exp_pos _).le),
    (hErr a).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hB,hE]) (by positivity)) (Real.exp_pos _).le),
    hG.trans (mul_le_mul_of_nonneg_right (by linarith only [hE]) (by positivity)), hF⟩

end FixedMass
