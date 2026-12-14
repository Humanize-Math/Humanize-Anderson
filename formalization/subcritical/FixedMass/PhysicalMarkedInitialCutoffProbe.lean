import FixedMass.PhysicalHeatVectorWeighted
import FixedMass.PhysicalHeatDomainWeighted
import FixedMass.PhysicalHeatKernelForm
import FixedMass.PhysicalCutoffIncrement

/-! The free cutoff integrated against a heat probe retains the same
weighted localization, with a factor equal to the cutoff time. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem exists_norm_weighted_cutoffGreen_physicalHeatVector_le {m α κ : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r), r ≤ 1 → 2*((1+α)*r^2) ≤ 1 →
      ∀ (x : UnitTorus),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let W := torusMultiplication (unitTorusExponentialWeight (screeningDistanceWeight x r κ))
      ‖W (K (physicalHeatVector ht x))‖ ≤ C := by
  obtain ⟨C,hC,hHeat⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := 1+α) hα hκ
  refine ⟨C,hC,?_⟩
  intro r hr hr₁ hFine x ht K W
  let t := α*r^2
  let τ := r^2
  let F := physicalHeatVector ht x
  let Q : UnitTorusOperator →L[ℂ] UnitTorusL2 := W.comp (ContinuousLinearMap.apply ℂ UnitTorusL2 F)
  have hτ : 0 < τ := sq_pos_of_pos hr
  have hPoint (s : ℝ) (hs : 0 < s) (hS : s ≤ τ) : ‖Q (massiveHeatPath m s)‖ ≤ C*r⁻¹^2 := by
    have hUpper : s+t ≤ (1+α)*r^2 := by dsimp only [t,τ] at *; linarith
    have hLower : α*r^2 ≤ s+t := le_add_of_nonneg_left hs.le
    have hTime : 2*(s+t) ≤ 1 := (mul_le_mul_of_nonneg_left hUpper (by norm_num)).trans hFine
    let hst := add_pos hs ht
    have h := hHeat hr hst hr₁ hTime hLower hUpper x univ MeasurableSet.univ
    rw [restrictedTorusL2_univ] at h
    change ‖W (massiveHeatPath m s F)‖ ≤ _
    rw [massiveHeatPath_of_pos hs,massiveHeat_eq_mass_mul_torusFourierHeat hs,ContinuousLinearMap.smul_apply,
      map_smul,physicalHeatVector_add hs ht,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_
    apply mul_le_of_le_one_left (by positivity)
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) hs.le)
  have hBound (a : ℝ) (ha : 0 < a) (haτ : a ≤ τ) : ‖Q K‖ ≤ ‖Q‖*a+C := by
    let Ka := cutoffGreen m a hm ha
    have hInt : IntervalIntegrable (massiveHeatPath m) volume a τ :=
      ((continuousOn_massiveHeatPath hm ha).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc haτ
    have hEq : Q K-Q Ka = ∫ s in a..τ,Q (massiveHeatPath m s) := by
      have h := cutoffGreenPath_sub_eq_integral hm ha haτ
      rw [cutoffGreenPath_of_pos hm hτ,cutoffGreenPath_of_pos hm ha] at h
      change K-Ka = _ at h
      rw [← map_sub,h]
      exact (Q.intervalIntegral_comp_comm hInt).symm
    have hIntNorm : ‖Q K-Q Ka‖ ≤ C*r⁻¹^2*(τ-a) := by
      rw [hEq]
      rw [← abs_of_nonneg (sub_nonneg.mpr haτ)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro s hs
      have hs' : s ∈ Ioc a τ := by simpa only [uIoc_of_le haτ] using hs
      exact hPoint s (ha.trans hs'.1) hs'.2
    have hScale : (C*r⁻¹^2)*τ = C := by dsimp only [τ]; field_simp [hr.ne']
    calc
      _ ≤ ‖Q K-Q Ka‖+‖Q Ka‖ := by simpa only [sub_add_cancel] using norm_add_le (Q K-Q Ka) (Q Ka)
      _ ≤ C*r⁻¹^2*(τ-a)+‖Q‖*a := add_le_add hIntNorm
        ((Q.le_opNorm Ka).trans (mul_le_mul_of_nonneg_left (cutoffGreen_norm_le hm ha) (norm_nonneg _)))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sub_le_self τ ha.le) (show 0 ≤ C*r⁻¹^2 by positivity)
        rw [hScale] at h
        linarith only [h]
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := min τ (ε/(‖Q‖+1))
  have ha : 0 < a := lt_min hτ (div_pos hε (by positivity))
  have haτ : a ≤ τ := min_le_left _ _
  have hSmall : ‖Q‖*a ≤ ε := by
    calc
      _ ≤ (‖Q‖+1)*a := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le
      _ ≤ (‖Q‖+1)*(ε/(‖Q‖+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp
  have h := hBound a ha haτ
  change ‖Q K‖ ≤ C+ε
  linarith only [h,hSmall]

end FixedMass
