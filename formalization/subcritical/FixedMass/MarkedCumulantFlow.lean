import FixedMass.OrdinaryCumulantFlow
import FixedMass.ScreeningRayleigh

/-! The derivative of the actual mixed cumulant with one marked
operator on a fixed interval between modifications, v9, §4.1. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators Classical FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {p : Measure Ω} [IsProbabilityMeasure p]

private theorem operator_tested_cumulant_derivative {s δ B : ℝ} (hδ : 0 < δ) (hB : 0 ≤ B)
    (A D : I → ℝ → Ω → UnitTorusOperator) (f g : I → UnitTorusL2)
    (hA : ∀ t ∈ Metric.ball s δ, ∀ i u, Measurable (fun sample ↦ A i t sample u))
    (hD : ∀ i u, Measurable (fun sample ↦ D i s sample u))
    (hNorm : ∀ sample t, t ∈ Metric.ball s δ → ∀ i, ‖A i t sample‖ ≤ B ∧ ‖D i t sample‖ ≤ B)
    (hDeriv : ∀ sample t, t ∈ Metric.ball s δ → ∀ i,
      HasDerivAt (fun v ↦ A i v sample) (D i t sample) t) :
    let X (i : I) (t : ℝ) (sample : Ω) := kernelPair (A i t sample) (f i) (g i)
    let Y (i : I) (t : ℝ) (sample : Ω) := kernelPair (D i t sample) (f i) (g i)
    HasDerivAt (fun t ↦ uvOrderedCumulant p (fun i ↦ X i t))
      (∑ i, uvOrderedCumulant p (update (fun j ↦ X j s) i (Y i s))) s := by
  intro X Y
  let Z (i : I) (t : ℝ) (sample : Ω) := if t ∈ Metric.ball s δ then X i t sample else 0
  let C := 1 + ∑ i, ‖f i‖ * B * ‖g i‖
  have hC (i : I) : ‖f i‖ * B * ‖g i‖ ≤ C := by
    have h := Finset.single_le_sum (f := fun i ↦ ‖f i‖ * B * ‖g i‖)
      (fun i _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) hB) (norm_nonneg _)) (Finset.mem_univ i)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hZ (i : I) (t : ℝ) : Measurable (Z i t) := by
    by_cases ht : t ∈ Metric.ball s δ
    · simpa only [Z, if_pos ht] using measurable_kernelPair (hA t ht i) (f i) (g i)
    · simpa only [Z, if_neg ht] using (measurable_const : Measurable (fun _ : Ω ↦ (0 : ℂ)))
  have hY (i : I) : Measurable (Y i s) := measurable_kernelPair (hD i) (f i) (g i)
  have hBnd (sample : Ω) (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) :
      ‖Z i t sample‖ ≤ C ∧ ‖Y i t sample‖ ≤ C := by
    have h := hNorm sample t ht i
    have hb (R : UnitTorusOperator) (hR : ‖R‖ ≤ B) : ‖kernelPair R (f i) (g i)‖ ≤ C :=
      (kernelPair_norm_le _ _ _).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (norm_nonneg _)) (norm_nonneg _)).trans (hC i))
    refine ⟨?_, hb (D i t sample) h.2⟩
    simpa only [Z, if_pos ht] using hb (A i t sample) h.1
  have hDZ (sample : Ω) (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) :
      HasDerivAt (fun u ↦ Z i u sample) (Y i t sample) t := by
    apply (hasDerivAt_kernelPair (hDeriv sample t ht i) (f i) (g i)).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with u hu
    exact if_pos hu
  have h := uvOrderedCumulant_hasDerivAt_dominated (P := p) Z Y hδ (fun n ↦ integrable_const (C ^ n))
    hZ hY hBnd hDZ
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hMid : (fun i ↦ Z i s) = fun i ↦ X i s := by funext i sample; exact if_pos hs
  rw [hMid] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
  simp only [Z, if_pos ht]

theorem marked_tested_cumulant_derivative {m r₀ s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ sample, ‖U sample‖ ≤ M)
    (hApply : ∀ u, Measurable (fun sample ↦ U sample u))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ sample, IsUnit (1 - U sample * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ sample, ‖ordinaryEffectivePath hm r₀ U t sample‖ ≤ D)
    (hJ : ∀ t ∈ Metric.ball s δ, ∀ sample, ‖effectiveMarked (cutoffGreenLog m hm r₀ t) (U sample)‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (mark : I) (f g : I → UnitTorusL2) :
    let V := ordinaryEffectivePath hm r₀ U
    let J (t : ℝ) (sample : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ t) (U sample)
    let H := cutoffHeatLog m hr
    let X (i : I) (t : ℝ) (sample : Ω) :=
      kernelPair (if i = mark then J t sample else V t sample) (f i) (g i)
    let Y (i : I) (t : ℝ) (sample : Ω) := kernelPair
      (if i = mark then J t sample * H t * V t sample + V t sample * H t * J t sample
        else V t sample * H t * V t sample) (f i) (g i)
    HasDerivAt (fun t ↦ uvOrderedCumulant p (fun i ↦ X i t))
      (∑ i, uvOrderedCumulant p (update (fun j ↦ X j s) i (Y i s))) s := by
  intro V J H X Y
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let A (i : I) (t : ℝ) (sample : Ω) := if i = mark then J t sample else V t sample
  let E (i : I) (t : ℝ) (sample : Ω) := if i = mark then
    J t sample * H t * V t sample + V t sample * H t * J t sample else V t sample * H t * V t sample
  have hVm (t : ℝ) (ht : t ∈ Metric.ball s δ) (u : UnitTorusL2) : Measurable (fun sample ↦ V t sample u) :=
    measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit t ht) u
  have hJm (t : ℝ) (ht : t ∈ Metric.ball s δ) (u : UnitTorusL2) : Measurable (fun sample ↦ J t sample u) := by
    let hτ := cutoffTime_pos hr t
    have hK := cutoffGreenPath_of_pos hm hτ
    have h := hUnit t ht
    simp only [cutoffGreenLog, hK] at h
    simpa only [J, cutoffGreenLog, hK] using measurable_effectiveMarked_apply U hM hU hApply hm hτ h u
  have hAm (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) (u : UnitTorusL2) :
      Measurable (fun sample ↦ A i t sample u) := by
    by_cases hi : i = mark
    · simpa only [A, if_pos hi] using hJm t ht u
    · simpa only [A, if_neg hi] using hVm t ht u
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hProd (L R : Ω → UnitTorusOperator) (hL : ∀ u, Measurable (fun sample ↦ L sample u))
      (hR : ∀ u, Measurable (fun sample ↦ R sample u)) (u : UnitTorusL2) :
      Measurable (fun sample ↦ (L sample * H s * R sample) u) :=
    measurable_operator_apply_random L hL ((H s).measurable.comp (hR u))
  have hEm (i : I) (u : UnitTorusL2) : Measurable (fun sample ↦ E i s sample u) := by
    by_cases hi : i = mark
    · simpa only [E, if_pos hi, ContinuousLinearMap.add_apply] using
        (hProd (J s) (V s) (hJm s hs) (hVm s hs) u).add (hProd (V s) (J s) (hVm s hs) (hJm s hs) u)
    · simpa only [E, if_neg hi] using hProd (V s) (V s) (hVm s hs) (hVm s hs) u
  have hProdBound (L R : UnitTorusOperator) {t : ℝ} (ht : t ∈ Metric.ball s δ)
      (hL : ‖L‖ ≤ D) (hR : ‖R‖ ≤ D) : ‖L * H t * R‖ ≤ D ^ 3 := by
    calc
      _ ≤ ‖L * H t‖ * ‖R‖ := norm_mul_le _ _
      _ ≤ (D * D) * D := mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hL (hH t ht) (norm_nonneg _) hD)) hR (norm_nonneg _) (mul_nonneg hD hD)
      _ = _ := by ring
  have hNorm (sample : Ω) (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) :
      ‖A i t sample‖ ≤ D + 2 * D ^ 3 ∧ ‖E i t sample‖ ≤ D + 2 * D ^ 3 := by
    have hv := hV t ht sample
    have hj := hJ t ht sample
    have h₀ : D ≤ D + 2 * D ^ 3 := le_add_of_nonneg_right (by positivity)
    have h₁ : D ^ 3 ≤ D + 2 * D ^ 3 := by nlinarith only [hD, pow_nonneg hD 3]
    have h₂ : D ^ 3 + D ^ 3 ≤ D + 2 * D ^ 3 := by linarith only [hD]
    by_cases hi : i = mark
    · simp only [A, E, if_pos hi]
      exact ⟨hj.trans h₀, ((norm_add_le _ _).trans (add_le_add (hProdBound _ _ ht hj hv)
        (hProdBound _ _ ht hv hj))).trans h₂⟩
    · simp only [A, E, if_neg hi]
      exact ⟨hv.trans h₀, (hProdBound _ _ ht hv hv).trans h₁⟩
  have hDeriv (sample : Ω) (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) :
      HasDerivAt (fun u ↦ A i u sample) (E i t sample) t := by
    by_cases hi : i = mark
    · simpa only [A, E, if_pos hi] using effective_marked_log_derivative hm hr (hUnit t ht sample)
    · simpa only [A, E, if_neg hi] using effective_potential_log_derivative hm hr (hUnit t ht sample)
  exact operator_tested_cumulant_derivative hδ (by positivity : 0 ≤ D + 2 * D ^ 3)
    A E f g hAm hEm hNorm hDeriv

theorem marked_tested_cumulant_heat_connector {m r₀ s M : ℝ} (hr : 0 < r₀) (hM : 1 ≤ M)
    (X : I → Ω → ℂ) (i : I) (V J : Ω → UnitTorusOperator) (f g : UnitTorusL2)
    (hX : ∀ j, Measurable (X j)) (hXb : ∀ j ω, ‖X j ω‖ ≤ M)
    (hV : ∀ u, Measurable (fun ω ↦ V ω u)) (hJ : ∀ u, Measurable (fun ω ↦ J ω u))
    (hVb : ∀ ω, ‖V ω‖ ≤ M) (hJb : ∀ ω, ‖J ω‖ ≤ M) :
    let e := torusOperatorFourierBasis 1
    let H := cutoffHeatLog m hr s
    let μ := heatConnectorMeasure m (cutoffTime r₀ s)
    uvOrderedCumulant p (update X i (fun ω ↦ kernelPair (J ω * H * V ω + V ω * H * J ω) f g)) =
      (∫ k, uvOrderedCumulant p (update X i (fun ω ↦ kernelPair (J ω) f (e k) *
        kernelPair (V ω) (e k) g)) ∂μ) +
      (∫ k, uvOrderedCumulant p (update X i (fun ω ↦ kernelPair (V ω) f (e k) *
        kernelPair (J ω) (e k) g)) ∂μ) := by
  intro e H μ
  let B := M + ‖f‖ * (M * ‖H‖ * M) * ‖g‖
  have hM₀ := zero_le_one.trans hM
  have hMB : M ≤ B := le_add_of_nonneg_right (by positivity)
  have hPairMeas (A D : Ω → UnitTorusOperator) (hA : ∀ u, Measurable (fun ω ↦ A ω u))
      (hD : ∀ u, Measurable (fun ω ↦ D ω u)) :
      Measurable (fun ω ↦ kernelPair (A ω * H * D ω) f g) := by
    have hProd (u : UnitTorusL2) : Measurable (fun ω ↦ (A ω * H * D ω) u) :=
      measurable_operator_apply_random A hA (H.measurable.comp (hD u))
    exact measurable_kernelPair hProd f g
  have hPairBound (A D : UnitTorusOperator) (hA : ‖A‖ ≤ M) (hD : ‖D‖ ≤ M) :
      ‖kernelPair (A * H * D) f g‖ ≤ B := by
    have hProd : ‖A * H * D‖ ≤ M * ‖H‖ * M :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hD (norm_nonneg _) (by positivity))
    exact (kernelPair_norm_le _ _ _).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hProd (norm_nonneg _)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left hM₀))
  have hs : (fun ω ↦ kernelPair (J ω * H * V ω + V ω * H * J ω) f g) =
      (fun ω ↦ kernelPair (J ω * H * V ω) f g) + (fun ω ↦ kernelPair (V ω * H * J ω) f g) := by
    funext ω
    simp only [kernelPair, ContinuousLinearMap.add_apply, inner_add_right, Pi.add_apply]
  rw [hs, uvOrderedCumulant_update_add_bounded (hM.trans hMB) X i _ _ hX
    (hPairMeas J V hJ hV) (hPairMeas V J hV hJ) (fun j ω ↦ (hXb j ω).trans hMB)
    (fun ω ↦ hPairBound _ _ (hJb ω) (hVb ω)) (fun ω ↦ hPairBound _ _ (hVb ω) (hJb ω)),
    testedCumulant_heat_connector hr hM X i J V f g hX hXb hJ hV hJb hVb,
    testedCumulant_heat_connector hr hM X i V J f g hX hXb hV hJ hVb hJb]

end FixedMass
