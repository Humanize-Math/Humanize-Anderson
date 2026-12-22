import Critical.LoopUniform
import Critical.LoopUnit

/-! The covariance spectrum is summable. Positive heat time
provides a uniform majorant on all finite partial sums. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D FixedMass Modes
variable {a b η τ : ℝ} {G Q : KineticMatrix}
variable (m : UnitTorusMollifier) {L ε ℓ : ℝ} {k : Grid 4}

theorem covariance_series (hL : 0 < L) (ht : 0 < T) :
    HasSum (fun k : Grid 4 => multiplier L T k * covariance m L⁻¹ k)
      (∫ x, (pair m).φ x * periodHeat4Real L T x) := by
  apply Complex.hasSum_ofReal.mp
  refine (test_series (pair m) hL ht).congr_fun fun k => ?_
  rw [pair_spectrum,Complex.ofReal_mul,covariance,← rescale]

theorem covariance_nn (ε : ℝ) (k : Grid 4) : 0 ≤ covariance m ε k :=
  (spectrum_range _ _).1

theorem covariance_bound :
    ∃ C ≥ (0:ℝ), ∀ {L : ℝ}, 2 ≤ L → 4*m.radius ≤ L →
      Summable (covariance m L⁻¹) ∧ (∑' k, covariance m L⁻¹ k) ≤ L^4 * C := by
  obtain ⟨C,hC,h⟩ := uniform_average (pair m)
  refine ⟨C,hC,?_⟩
  intro L hl hx
  have hp : 0 < L := by linarith only [hl]
  have hi : (pair m).radius ≤ L/2 := by change 2*m.radius ≤ _;linarith only [hx]
  have hf (s : Finset (Grid 4)) : ∑ k ∈ s, covariance m L⁻¹ k ≤ L^4*C := by
    let F (t : ℝ) := L^4 * ∑ k ∈ s, multiplier L t k * covariance m L⁻¹ k
    have hc : Continuous F := by unfold F multiplier;fun_prop
    have hz : F 0 = ∑ k ∈ s, covariance m L⁻¹ k := by
      unfold F
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [multiplier,neg_zero,zero_mul,Real.exp_zero,mul_one,← mul_assoc,← mul_pow,
        mul_inv_cancel₀ hp.ne',one_pow,one_mul]
    rw [← hz]
    refine le_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))) ?_
    filter_upwards [self_mem_nhdsWithin,Filter.Eventually.filter_mono
      nhdsWithin_le_nhds (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
    have hh := covariance_series m hp ht
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_trans _ (h hl hi ht hu)
    rw [← hh.tsum_eq]
    exact hh.summable.sum_le_tsum s (fun k _ =>
      mul_nonneg (multiplier_pos hp t k).le (covariance_nn m _ _))
  have hs := summable_of_sum_le (covariance_nn m L⁻¹) hf
  exact ⟨hs,le_of_tendsto' hs.hasSum hf⟩

end Critical.TwoLoop.Return
