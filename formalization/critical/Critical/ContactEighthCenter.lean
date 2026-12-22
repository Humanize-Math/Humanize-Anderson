import Critical.ContactHeatDual

/-! Centering costs a fixed factor in the pointwise test. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact.Dual
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → ℂ} {A : ℝ}

theorem mean_power (hj : Integrable (fun z => ‖F z‖^58) μ) :
    ‖∫ z, F z ∂μ‖^58 ≤ ∫ z, ‖F z‖^58 ∂μ := by
  let m := ∫ z, F z ∂μ
  have hh : ‖dual m*m‖ ≤ 57*‖m‖^58 + ∫ z, ‖F z‖^58 ∂μ := by
    have hc : Integrable (fun _ : Ω => 57*‖m‖^58) μ := integrable_const _
    rw [show dual m*m = ∫ z, dual m * F z ∂μ by unfold m; rw [integral_const_mul]]
    refine (norm_integral_le_of_norm_le (hc.add hj)
      (.of_forall fun z => dual_bound m (F z))).trans_eq ?_
    rw [integral_add' hc hj]
    simp
  rw [norm_mul,dual_size,mul_assoc,← pow_succ,show (57:ℕ)+1 = 58 by decide] at hh
  change ‖m‖^58 ≤ _
  linarith only [hh]

theorem center_power (hj : Integrable (fun z => ‖F z‖^58) μ)
    (h : (∫ z, ‖F z‖^58 ∂μ) ≤ (A/4)^58) :
    (∫ z, ‖F z - ∫ u, F u ∂μ‖^58 ∂μ) ≤ A^58 := by
  let m := ∫ z, F z ∂μ
  have hc : Integrable (fun _ : Ω => ‖m‖^58) μ := integrable_const _
  have hv (z : Ω) : ‖F z-m‖^58 ≤ (2:ℝ)^58 * (‖F z‖^58+‖m‖^58) := by
    have hu := (norm_sub_le (F z) m).trans
      ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 58).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total ‖F z‖ ‖m‖ with h₁|h₁
    · rw [max_eq_right h₁]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h₁]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _)
  have he := (mean_power hj).trans h
  refine (integral_mono_of_nonneg (.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
    ((hj.add hc).const_mul ((2:ℝ)^58)) (.of_forall hv)).trans ?_
  rw [integral_const_mul,integral_add' hj hc,integral_const,measureReal_univ_eq_one,one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add h he) (by positivity : 0 ≤ (2:ℝ)^58)).trans ?_
  rw [div_pow]
  have hh : 0 ≤ A^58 := Even.pow_nonneg (by decide : Even 58) _
  linarith only [hh]

end Critical.Trajectory.FirstContact.Contact.Dual
