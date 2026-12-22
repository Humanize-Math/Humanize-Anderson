import PaperAlignment.PowerLogPrice

/-! Any requested inverse power at fixed exponent of the radius ratio. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open Filter Topology
set_option maxHeartbeats 470000

theorem motion_budget (M N : ℝ) {θ : ℝ} (ht : 0 < θ) :
    ∀ᶠ A in atTop, ∀ {g H D : ℝ}, 0 < g → 1 ≤ g*A → 0 ≤ H → 0 ≤ D →
      motionLog A M * ((A^θ)⁻¹*(D + Real.exp (-A)*H/2)/g) ≤
        motionConstant M * (1+Real.log A)^10 * (D/(g*A^θ)) + A^(-N)*H := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N+11) 1 zero_lt_one).const_mul
    (motionConstant M)
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with A he ha hl g H D hg hu hh hd
  have ha' := zero_lt_one.trans_le ha
  have hc := motionConstant_nn M
  have hl' := zero_le_one.trans hl
  have hr : 1+Real.log A ≤ A := by linarith only [Real.log_le_sub_one_of_pos ha']
  have hb : (A^θ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow ha ht.le)
  have hg' : g⁻¹ ≤ A := by rw [←one_div,div_le_iff₀ hg,mul_comm]; exact hu
  have hv : motionConstant M * A^11 * Real.exp (-A) ≤ A^(-N) := by
    rw [Real.rpow_neg ha'.le,← one_div,le_div_iff₀ (by positivity)]
    rw [Real.rpow_add ha',show (11:ℝ) = ((11:ℕ):ℝ) by norm_num,Real.rpow_natCast,neg_one_mul] at he
    exact le_trans (le_of_eq (by ring)) he
  refine (mul_le_mul_of_nonneg_right (motionLog_le hl M) (by positivity :
    0 ≤ (A^θ)⁻¹*(D + Real.exp (-A)*H/2)/g)).trans ?_
  let U := motionConstant M * (1+Real.log A)^10
  have hU : 0 ≤ U := by unfold U; positivity
  have hsplit : U*((A^θ)⁻¹*(D + Real.exp (-A)*H/2)/g) =
      U*(D/(g*A^θ)) + U*((A^θ)⁻¹*(Real.exp (-A)*H/2)*g⁻¹) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hsplit]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ motionConstant M * A^10 * (1*(Real.exp (-A)*H)*A) := by
      unfold U
      have h₂ : Real.exp (-A)*H/2 ≤ Real.exp (-A)*H := half_le_self (by positivity)
      gcongr
    _ = motionConstant M * A^11 * Real.exp (-A) * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv hh

end Critical.Tangent.FreeSum
