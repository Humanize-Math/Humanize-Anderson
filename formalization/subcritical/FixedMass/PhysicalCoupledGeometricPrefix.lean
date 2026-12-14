import FixedMass.PhysicalCandidateScheduleBound

/-! The geometric schedule through one of its own radii is exactly its
initial segment. This includes the corresponding marked Poisson laws. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

theorem screeningCount_screeningRadius {r₀ a : ℝ} (hr : 0 < r₀) (ha : 1 < a) (n : ℕ) :
    screeningCount r₀ a (screeningRadius r₀ a n) = n := by
  have hrw : screeningRadius r₀ a n / r₀ = a^n := by
    unfold screeningRadius
    field_simp [hr.ne']
  rw [screeningCount,hrw,Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos ha).ne',Nat.floor_natCast]

theorem physicalStagePrefix_castSucc_eq {n : ℕ} (q : Fin n → ScreeningRadius) (i : Fin n) :
    physicalStagePrefix q i ∘ Fin.castSucc = q ∘ Fin.castLE i.isLt.le := by
  funext j
  exact congrArg q (Fin.ext rfl)

theorem physicalStagePrefix_prefix {n : ℕ} (q : Fin n → ScreeningRadius) (i : Fin n)
    (j : Fin (i.val+1)) :
    physicalStagePrefix (physicalStagePrefix q i) j =
      physicalStagePrefix q (Fin.castLE i.isLt j) := by
  funext k
  exact congrArg q (Fin.ext rfl)

theorem geometricScreeningSteps_radius_prefix_le {r₀ a r B δ : ℝ} (h₀ : 0 < r₀) (ha : 1 < a)
    (i : Fin (screeningCount r₀ a r)) (j : Fin (i.val+1)) :
    (physicalStagePrefix (geometricScreeningSteps h₀ ha B δ) i j).radius ≤
      ((geometricScreeningSteps h₀ ha B δ) i).radius := by
  change r₀*a^(j.val+1) ≤ r₀*a^(i.val+1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le (by omega)) h₀.le

theorem geometricScreeningSteps_radius_lower {r₀ a r B δ : ℝ} (h₀ : 0 < r₀) (ha : 1 < a)
    (i : Fin (screeningCount r₀ a r)) :
    r₀ ≤ ((geometricScreeningSteps h₀ ha B δ) i).radius := by
  change r₀ ≤ r₀*a^(i.val+1)
  exact le_mul_of_one_le_right h₀.le (one_le_pow₀ ha.le)

theorem geometricScreeningSteps_radius_upper {r₀ a r B δ : ℝ} (h₀ : 0 < r₀) (ha : 1 < a)
    (hr : r₀ ≤ r) (i : Fin (screeningCount r₀ a r)) :
    ((geometricScreeningSteps h₀ ha B δ) i).radius ≤ r :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha.le i.isLt) h₀.le).trans
    (screeningCount_brackets h₀ ha hr).1

theorem geometricScreeningCount_log_bound {ε c a r : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (ha : 1 < a) (hr : c*ε ≤ r) (hr₁ : r ≤ 1)
    (hLog : |Real.log c| ≤ logCutoff ε) :
    (screeningCount (c*ε) a r : ℝ) ≤ (2/Real.log a)*logCutoff ε := by
  have h₀ : 0 < c*ε := mul_pos hc hε
  have hL : logCutoff ε = -Real.log ε := by rw [logCutoff,one_div,Real.log_inv]
  have hTime : Real.log (r/(c*ε)) ≤ 2*logCutoff ε := by
    have hrp : 0 < r := h₀.trans_le hr
    rw [Real.log_div hrp.ne' h₀.ne',Real.log_mul hc.ne' hε.ne']
    linarith only [Real.log_nonpos hrp.le hr₁,neg_abs_le (Real.log c),hLog,hL]
  exact (screeningCount_le_logCost h₀ ha hr hTime).trans_eq (by ring)

end
end FixedMass
