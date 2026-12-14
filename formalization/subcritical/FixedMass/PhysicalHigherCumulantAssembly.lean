import FixedMass.PhysicalCumulantClockTelescoping
import FixedMass.CumulantClockDecayIntegral

/-! Assembly of all ordinary higher-cumulant flow and jump terms, at
one output radius, with a bound independent of the total elapsed clock. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal BigOperators

noncomputable section
namespace FixedMass

theorem normalizedEndpointProfiles_highOrder_bound {L : ℝ} [Fact (0 < L)] {I : Type*} [Fintype I]
    (R : ℝ) (p k : ℕ) (n : ℕ) (before after : ℕ → (I → PAMTorus L) → ℂ)
    (t : ℕ → ℝ) (ht : Monotone t) {T c D : ℝ} (hT : t n ≤ T) (hc : 0 < c) (hD : 0 ≤ D)
    (J : ℝ≥0∞) :
    let N (F : (I → PAMTorus L) → ℂ) := aritySpatialScale R k * endpointAnchoredNorm R p F
    (∀ j < n, Measurable (before j)) →
    (∀ j < n, N (before j) ≤ N (after j) +
      ∫⁻ s in Ioc (t j) (t (j+1)), ENNReal.ofReal (D*Real.exp (-c*(T-s)))) →
    (∀ j < n, N (fun x ↦ after (j+1) x - before j x) ≤ J) →
    N (after n) ≤ N (after 0) + ENNReal.ofReal (D/c) + (n : ℝ≥0∞)*J := by
  intro N hMeas hFlow hJump
  have h := normalizedEndpointProfiles_telescope R p k n before after
    (fun j ↦ ∫⁻ s in Ioc (t j) (t (j+1)), ENNReal.ofReal (D*Real.exp (-c*(T-s)))) (fun _ ↦ J)
    hMeas hFlow hJump
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←add_assoc] at h
  exact h.trans (add_le_add_right
    (add_le_add_left (sum_lintegral_Ioc_clock_exp_le t ht n hT hc hD) _) _)

theorem ordinaryHighOrder_clock_power {k : ℕ} (hk : 3 ≤ k) (t : ℝ) :
    Real.exp t^(4-2*(k : ℤ)) = Real.exp (-(2*(k : ℝ)-4)*t) := by
  have hInt : (4-2*(k : ℤ)) = -((2*k-4 : ℕ) : ℤ) := by
    omega
  rw [hInt,zpow_neg,zpow_natCast,← Real.exp_nat_mul,← Real.exp_neg]
  congr 1
  have hK : 4 ≤ 2*k := by omega
  rw [Nat.cast_sub hK]
  push_cast
  ring

end FixedMass

