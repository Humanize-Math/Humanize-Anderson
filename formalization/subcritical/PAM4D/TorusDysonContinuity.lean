import PAM4D.TorusDysonDuhamelOperator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exact Duhamel operator is continuous at every positive time. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal ContinuousMap Topology

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

set_option maxHeartbeats 600000 in
theorem compactTorusDysonOperatorPositive_continuousAt (U : C(PAMTorus L, ℂ))
    {M : ℝ} (hM : 0 ≤ M) (hUM : ∀ x, ‖U x‖ ≤ M) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s) t := by
  let T (s : ℝ) := compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s
  let P (s : ℝ) := torusFreeHeatPositive L s
  let V := torusMultiplication U
  let E (q s : ℝ) := P (q-s) * V * T s
  let Q (q : ℝ) := (Ioo (0 : ℝ) q).indicator (E q)
  let B := M * Real.exp (M*(t+1))
  let W := (Ioo (0 : ℝ) (t+1)).indicator (fun _ => B)
  have hV : ‖V‖ ≤ M := (torusMultiplication_norm_le U).trans ((ContinuousMap.norm_le _ hM).mpr hUM)
  have hSm := compactTorusDysonOperatorPositive_stronglyMeasurable U.continuous.measurable hM hUM
  have hQm (q : ℝ) : AEStronglyMeasurable (Q q) volume := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioo]
    have hP : ContinuousOn (fun s : ℝ => P (q-s)) (Ioo 0 q) :=
      (torusFreeHeatPositive_continuousOn (L := L)).comp
        (continuous_const.sub continuous_id).continuousOn (fun s hs => sub_pos.mpr hs.2)
    exact ((hP.aestronglyMeasurable measurableSet_Ioo).mul aestronglyMeasurable_const).mul hSm.aestronglyMeasurable
  have hWI : Integrable W := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 (t+1))) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact integrable_const B
  have hBd : ∀ᶠ q in 𝓝 t, ∀ᵐ s ∂(volume : Measure ℝ), ‖Q q s‖ ≤ W s := by
    filter_upwards [Iio_mem_nhds (show t < t+1 by linarith)] with q hq
    refine .of_forall fun s => ?_
    by_cases hs : s ∈ Ioo (0 : ℝ) q
    · have hsb : s ∈ Ioo (0 : ℝ) (t+1) := ⟨hs.1, hs.2.trans hq⟩
      have hPa : ‖P (q-s)‖ ≤ 1 := by
        change ‖torusFreeHeatPositive L (q-s)‖ ≤ 1
        rw [torusFreeHeatPositive, dif_pos (sub_pos.mpr hs.2)]
        exact torusFourierHeat_norm_le _ _
      have hTa : ‖T s‖ ≤ Real.exp (M*s) := by
        change ‖compactTorusDysonOperatorPositive U.continuous.measurable hM hUM s‖ ≤ _
        rw [compactTorusDysonOperatorPositive, dif_pos hs.1]
        exact compactTorusDysonOperator_norm_le U.continuous.measurable hM hUM hs.1
      change ‖(Ioo (0 : ℝ) q).indicator (E q) s‖ ≤ (Ioo (0 : ℝ) (t+1)).indicator (fun _ => B) s
      rw [indicator_of_mem hs, indicator_of_mem hsb]
      calc
        _ ≤ (‖P (q-s)‖ * ‖V‖) * ‖T s‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (1 * M) * Real.exp (M*(t+1)) :=
          mul_le_mul (mul_le_mul hPa hV (norm_nonneg _) zero_le_one)
            (hTa.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsb.2.le hM))) (norm_nonneg _)
            (mul_nonneg zero_le_one hM)
        _ = B := by rw [one_mul]
    · have hW : 0 ≤ W s := by
        change 0 ≤ (Ioo (0 : ℝ) (t+1)).indicator (fun _ => B) s
        exact indicator_nonneg (fun _ _ => mul_nonneg hM (Real.exp_nonneg _)) s
      change ‖(Ioo (0 : ℝ) q).indicator (E q) s‖ ≤ W s
      rw [indicator_of_not_mem hs, norm_zero]
      exact hW
  have hLim : ∀ᵐ s ∂(volume : Measure ℝ), Tendsto (fun q => Q q s) (𝓝 t) (𝓝 (Q t s)) := by
    have hAE : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      rw [ae_iff]
      simp
    filter_upwards [hAE] with s hst
    by_cases hS : 0 < s
    · rcases lt_or_gt_of_ne hst with hs | hs
      · have hPt : ContinuousAt (fun q => P (q-s)) t :=
          by
            have hArg : ContinuousAt (fun q : ℝ => q-s) t :=
              (continuous_id.sub continuous_const).continuousAt
            have hOut : ContinuousAt P (t-s) :=
              ((torusFreeHeatPositive_continuousOn (L := L) _ (sub_pos.mpr hs)).continuousAt
                (Ioi_mem_nhds (sub_pos.mpr hs)))
            exact ContinuousAt.comp (f := fun q : ℝ => q-s) (x := t) (g := P) hOut hArg
        have hL : Tendsto (fun q => E q s) (𝓝 t) (𝓝 (E t s)) :=
          (hPt.tendsto.mul tendsto_const_nhds).mul tendsto_const_nhds
        have hEq : (fun q => E q s) =ᶠ[𝓝 t] (fun q => Q q s) := by
          filter_upwards [Ioi_mem_nhds hs] with q hq
          exact (indicator_of_mem (show s ∈ Ioo (0 : ℝ) q from ⟨hS,hq⟩) _).symm
        have htQ : Q t s = E t s := indicator_of_mem (show s ∈ Ioo (0 : ℝ) t from ⟨hS,hs⟩) _
        rw [htQ]
        exact hL.congr' hEq
      · have htQ : Q t s = 0 := indicator_of_not_mem (not_mem_Ioo_of_ge hs.le) _
        rw [htQ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Iio_mem_nhds hs] with q hq
        exact (indicator_of_not_mem (not_mem_Ioo_of_ge hq.le) (E q)).symm
    · have hZ (q : ℝ) : Q q s = 0 := indicator_of_not_mem (not_mem_Ioo_of_le (le_of_not_gt hS)) _
      simpa only [hZ] using (tendsto_const_nhds (x := (0 : PhysicalTorusOperator L)) (f := 𝓝 t))
  have hConv := tendsto_integral_filter_of_dominated_convergence W
    (.of_forall hQm) hBd hWI hLim
  have hD (q : ℝ) (hq : 0 < q) : T q = P q + ∫ s, Q q s := by
    change compactTorusDysonOperatorPositive U.continuous.measurable hM hUM q =
      P q + ∫ s, (Ioo (0 : ℝ) q).indicator (E q) s
    rw [integral_indicator measurableSet_Ioo, compactTorusDysonOperatorPositive, dif_pos hq]
    exact compactTorusDysonOperator_duhamel U hM hUM hq
  have hPc : ContinuousAt P t :=
    ((torusFreeHeatPositive_continuousOn (L := L)) t ht).continuousAt (Ioi_mem_nhds ht)
  have h := hPc.tendsto.add hConv
  change Tendsto T (𝓝 t) (𝓝 (T t))
  rw [hD t ht]
  refine h.congr' ?_
  filter_upwards [Ioi_mem_nhds ht] with q hq
  exact (hD q hq).symm

end PAM4D
