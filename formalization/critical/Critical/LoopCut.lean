import Critical.LoopTrace
import Critical.LoopRelative
import Critical.LoopReciprocal

/-! The part after the covariance scale costs the integral of
the positive return trace. This avoids a logarithmic loss from
applying Cauchy-Schwarz to the entire momentum sum. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

def rest (a : ℝ) (k : Grid 4) :=
  ∫ t in a..(1:ℝ), freeHeatSymbol t (massiveFrequency 1 k)

theorem rest_nonneg (hu : a ≤ 1) (k : Grid 4) : 0 ≤ rest a k :=
  intervalIntegral.integral_nonneg hu (fun _ _ => (Real.exp_pos _).le)

theorem rest_sum : ∃ C ≥ (0:ℝ), ∀ s : Finset (Grid 4), ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∑ k ∈ s, rest a k ≤ C/a := by
  obtain ⟨C,hC,h⟩ := trace_bound
  refine ⟨C,hC,?_⟩
  intro s a ha hu
  let F (k : Grid 4) (t : ℝ) := freeHeatSymbol t (massiveFrequency 1 k)
  have hc (k) : Continuous (F k) := by unfold F freeHeatSymbol;fun_prop
  change (∑ k ∈ s, ∫ t in a..(1:ℝ), F k t) ≤ _
  rw [← intervalIntegral.integral_finset_sum (f := F)
    (fun k _ => (hc k).intervalIntegrable _ _)]
  refine (intervalIntegral.integral_mono_on hu
    (Continuous.intervalIntegrable (by unfold freeHeatSymbol;fun_prop) _ _)
    ((reciprocal ha hu).2.const_mul C)
    (fun t hz => h s t (ha.trans_le hz.1) hz.2)).trans ?_
  rw [intervalIntegral.integral_const_mul,integral_square ha hu,inv_one,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC

theorem scalar_cut (ha : 0 < a) (hu : τ ≤ 1) (s : ℝ) :
    cutoffGreenSymbol τ a ≤ s + ∫ t in s..(1:ℝ), freeHeatSymbol t a := by
  have hh : cutoffGreenSymbol τ a ≤ cutoffGreenSymbol 1 a := by
    unfold cutoffGreenSymbol freeHeatSymbol
    apply div_le_div_of_nonneg_right _ ha.le
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hu) ha.le)) _
  have hf : Continuous (fun t => freeHeatSymbol t a) := by unfold freeHeatSymbol;fun_prop
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 s) (hf.intervalIntegrable s 1)
  rw [heat_time ha,heat_time ha] at he
  rw [← he] at hh
  exact hh.trans (add_le_add (cutoffGreenSymbol_le_time ha) le_rfl)

theorem scalar_matrix (hQ : matrixCube Q (1/8)) (ht : 0 < τ) (hu : τ ≤ 1)
    (a : ℝ) (k : Grid 4) :
    cutoffGreenSymbol τ (matrixSymbol Q k) ≤ 2*(a+rest a k) := by
  let b := massiveFrequency 1 k
  have hp := massiveFrequency_pos zero_lt_one k
  have hh : b/2 ≤ matrixSymbol Q k := by
    have hh : b ≤ 2*matrixSymbol Q k := (matrixHeat Q hQ).lower k
    linarith only [hh]
  have h₀ := (ordered ht (half_pos hp) hh).1
  have h₁ := (ordered ht (half_pos hp) (half_le_self hp.le)).2
  have he : cutoffGreenSymbol τ (b/2) ≤ 2*cutoffGreenSymbol τ b := by
    apply le_of_mul_le_mul_right _ hp
    unfold b
    linarith only [h₁]
  exact h₀.trans (he.trans (mul_le_mul_of_nonneg_left (scalar_cut hp hu a) (by norm_num)))

end Critical.TwoLoop.Return
