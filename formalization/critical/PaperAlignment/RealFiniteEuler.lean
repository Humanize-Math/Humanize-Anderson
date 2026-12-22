import PaperAlignment.RealFiniteLog
import PaperAlignment.RealFinite

/-! Identification with the classical Euler--Mascheroni constant from harmonic sums.
No asymptotic expansion of the exponential integral is used. -/
noncomputable section
namespace Critical.TwoLoop.Return.FinitePart
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology Matrix
set_option maxHeartbeats 550000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier) {t : ℝ} {Q : Entries}

open Layer

theorem harmonic_error {n : ℕ} (hn : 0 < n) :
    0 ≤ (∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)) - Real.log (n:ℝ) - eulerConstant ∧
    (∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)) - Real.log (n:ℝ) - eulerConstant ≤
      (∫ u in Ioi (0:ℝ), Real.exp (-u) * u) / (n:ℝ) := by
  let e (u : ℝ) := Real.log u * Real.exp (-u) -
    (Real.log (n:ℝ) * Real.exp (-u) + moment n u)
  have he (u : ℝ) : e u = (Real.log u - (Real.log (n:ℝ) + Real.log (1-shrink n u))) *
      Real.exp (-u) := by unfold e moment; ring
  obtain ⟨hi,hj⟩ := moment_eval hn
  have hc : IntegrableOn (fun u => Real.log (n:ℝ) * Real.exp (-u)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hs : IntegrableOn e (Ioi 0) := log_exponential.sub (hc.add hi)
  have hval : (∫ u in Ioi 0, e u) =
      (∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)) - Real.log (n:ℝ) - eulerConstant := by
    unfold e
    erw [integral_sub log_exponential (hc.add hi),integral_add hc hi,
      integral_const_mul, integral_exp_neg_Ioi_zero,hj,eulerConstant]
    ring
  rw [← hval,← integral_div]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [he]
    exact mul_nonneg (log_cost hn hu).1 (Real.exp_pos _).le
  · apply integral_mono_ae hs (mean_integrable.div_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [he]
    exact (mul_le_mul_of_nonneg_right (log_cost hn hu).2 (Real.exp_pos _).le).trans_eq
      (by ring)

theorem eulerConstant_harmonic :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)) - Real.log (n:ℝ))
      atTop (𝓝 eulerConstant) := by
  have he : Tendsto (fun n : ℕ =>
      (∫ u in Ioi (0:ℝ), Real.exp (-u) * u) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,he.eventually (gt_mem_nhds hε)] with n hn h
  obtain ⟨hl,hu⟩ := harmonic_error hn
  rw [Real.dist_eq,abs_of_nonneg hl]
  exact hu.trans_lt h

end Critical.TwoLoop.Return.FinitePart
end
