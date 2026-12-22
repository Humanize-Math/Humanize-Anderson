import PAM4D.WilsonSectorClock
import PAM4D.WilsonClockFTC

/-!
# Exact integration through a positive-rate Wilson clock
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace PAM4D

theorem wilsonSectorHeatTime_measurable (ε ρ γ a : ℝ) :
    Measurable (wilsonSectorHeatTime ε ρ γ a) :=
  measurable_const.mul (wilsonHeatTime_measurable (Real.sqrt a * ε) (Real.sqrt a * ρ) (γ/a))

theorem wilsonSectorJacobian_measurable (ρ γ a : ℝ) :
    Measurable (wilsonSectorJacobian ρ γ a) :=
  measurable_const.mul ((wilsonClockJacobian_measurable (Real.sqrt a * ρ) (γ/a)).comp
    (measurable_const.mul measurable_id))

theorem wilsonSectorClock_integral_derivative {ε ρ γ a t : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hγ : 0 < γ) (ha : 0 < a) (hερ : ε ≤ ρ)
    (ht₀ : 0 ≤ t) (ht : t < wilsonSectorFullEnd ε ρ γ a)
    (F D : ℝ → ℂ) (hD : ContinuousOn D (Ioi 0))
    (hDeriv : ∀ s > 0, HasDerivAt F (D s) s) :
    (∫ x in (0 : ℝ)..t,
      wilsonSectorJacobian ρ γ a (wilsonSectorHeatTime ε ρ γ a x) • D (wilsonSectorHeatTime ε ρ γ a x)) =
      F (wilsonSectorHeatTime ε ρ γ a t) - F (wilsonSectorHeatTime ε ρ γ a 0) := by
  let g (s : ℝ) := a⁻¹*s
  let F' := F ∘ g
  let D' (s : ℝ) := a⁻¹ • D (g s)
  have hg : Continuous g := continuous_const.mul continuous_id
  have hD' : ContinuousOn D' (Ioi 0) :=
    continuousOn_const.smul (hD.comp hg.continuousOn (fun s hs ↦ mul_pos (inv_pos.mpr ha) hs))
  have hDeriv' (s : ℝ) (hs : 0 < s) : HasDerivAt F' (D' s) s := by
    have hG : HasDerivAt g a⁻¹ s := by
      simpa only [g,id_eq,mul_one] using (hasDerivAt_id s).const_mul a⁻¹
    exact (hDeriv (g s) (mul_pos (inv_pos.mpr ha) hs)).scomp s hG
  have h := wilsonClock_integral_derivative (mul_pos (Real.sqrt_pos.mpr ha) hε)
    (mul_pos (Real.sqrt_pos.mpr ha) hρ) (div_pos hγ ha)
    (mul_le_mul_of_nonneg_left hερ (Real.sqrt_nonneg a)) ht₀ ht F' D' hD' hDeriv'
  convert h using 2
  funext x
  unfold wilsonSectorJacobian wilsonSectorHeatTime D' g
  rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul,smul_smul,mul_comm]

end PAM4D
