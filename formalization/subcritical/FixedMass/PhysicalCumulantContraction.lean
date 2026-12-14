import FixedMass.PhysicalHeatCumulant
import FixedMass.PhysicalHeatConnector
import FixedMass.CumulantConnectors
import FixedMass.OrdinaryCumulantFlow
import FixedMass.MarkedCumulantFlow

/-! Inserting the residual two-endpoint heat kernel inside the moment
partition formula for the actual screened cumulants. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators Classical FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]

set_option maxHeartbeats 2750000 in
theorem physicalCumulant_updated_cutoffHeatLog_contract {m r₀ α D : ℝ}
    (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hD : 0 ≤ D)
    (X : I → Ω → ℂ) (i : I) (A B : Ω → UnitTorusOperator) (x y : UnitTorus)
    (hX : ∀ j, Measurable (X j)) (hXb : ∀ j ω, ‖X j ω‖ ≤ D)
    (hA : ∀ u, Measurable (fun ω ↦ A ω u)) (hB : ∀ u, Measurable (fun ω ↦ B ω u))
    (hAb : ∀ ω, ‖A ω‖ ≤ D) (hBb : ∀ ω, ‖B ω‖ ≤ D) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let Y (ω : Ω) := physicalHeatSmoothedKernel ht (A ω * cutoffHeatLog m hr s * B ω) (x,y)
    let left (u v : UnitTorus) (ω : Ω) := physicalResidualConnector m α τ (u - v) *
      physicalHeatSmoothedKernel ht (A ω) (x,u)
    let right (v : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (B ω) (v,y)
    uvOrderedCumulant P (update X i Y) = ∫ z : UnitTorus × UnitTorus,
      uvOrderedCumulant P (update X i (left z.1 z.2 * right z.2)) := by
  classical
  intro τ ht Y left right
  let Z := UnitTorus × UnitTorus
  let L (z : Z) := left z.1 z.2
  let R (z : Z) := right z.2
  let H := cutoffHeatLog m hr s
  let K := physicalResidualConnector m α τ
  let c : ℂ := ((2 * τ * Real.exp (-τ * m) : ℝ) : ℂ)
  have hConst : Continuous (fun _ : UnitTorus ↦ c) := continuous_const
  have hK0 : Continuous (fun z : UnitTorus ↦ torusHeatKernel 1 (smoothingResidualTime α τ) (z,0)) :=
    (physicalHeatKernelContinuous (smoothingResidualTime α τ)
      (smoothingResidualTime_pos hα' (cutoffTime_pos hr s))).continuous.comp
        (continuous_id.prodMk continuous_const)
  have hK : Continuous K := (hConst.mul hK0).congr fun z ↦ by
    simp only [physicalResidualConnector, torusHeatKernel, sub_zero, K, c]
  have hL : Measurable (uncurry L) := by
    have h : Measurable (fun p : Z × Ω ↦ K (p.1.1 - p.1.2)) :=
      hK.measurable.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))
    have hMap : Measurable (fun p : Z × Ω ↦ ((x,p.1.1),p.2)) :=
      (measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have hAK : Measurable (fun p : Z × Ω ↦ physicalHeatSmoothedKernel ht (A p.2) (x,p.1.1)) := by
      change Measurable ((fun p : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (A p.2) p.1) ∘
        (fun p : Z × Ω ↦ ((x,p.1.1),p.2)))
      exact (measurable_physicalHeatKernelField ht A hA).comp hMap
    change Measurable (fun p : Z × Ω ↦ K (p.1.1 - p.1.2) * physicalHeatSmoothedKernel ht (A p.2) (x,p.1.1))
    exact h.mul hAK
  have hR : Measurable (uncurry R) := by
    have hMap : Measurable (fun p : Z × Ω ↦ ((p.1.2,y),p.2)) :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    change Measurable ((fun p : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ht (B p.2) p.1) ∘
      (fun p : Z × Ω ↦ ((p.1.2,y),p.2)))
    exact (measurable_physicalHeatKernelField ht B hB).comp hMap
  have hy : Measurable Y := by
    letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
    change Measurable (fun ω ↦ kernelPair (A ω * H * B ω) (physicalHeatVector ht x) (physicalHeatVector ht y))
    exact (innerSL ℂ (physicalHeatVector ht x)).measurable.comp
      (measurable_operator_apply_random A hA (H.measurable.comp (hB (physicalHeatVector ht y))))
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  obtain ⟨G,hG⟩ := (isCompact_range hK.norm).bddAbove
  have hGK (z : UnitTorus) : ‖K z‖ ≤ G := hG (mem_range_self z)
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hGK 0)
  let M := 1 + (D + C * (D * ‖H‖ * D) + G * (C * D) + C * D)
  have hNonneg : 0 ≤ C * (D * ‖H‖ * D) ∧ 0 ≤ G * (C * D) ∧ 0 ≤ C * D := ⟨by positivity,by positivity,by positivity⟩
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.1,hNonneg.2.2,hD]
  have hXM (j : I) (ω : Ω) : ‖X j ω‖ ≤ M := (hXb j ω).trans (by
    dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.1,hNonneg.2.2])
  have hYM (ω : Ω) : ‖Y ω‖ ≤ M := by
    refine (hKer _ _).trans ?_
    have hProduct : ‖A ω * H * B ω‖ ≤ D * ‖H‖ * D := calc
      _ ≤ ‖A ω * H‖ * ‖B ω‖ := norm_mul_le _ _
      _ ≤ D * ‖H‖ * D := mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hAb ω) (norm_nonneg _)))
        (hBb ω) (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hProduct hC).trans ?_
    dsimp only [M]
    linarith only [hNonneg.2.1,hNonneg.2.2,hD]
  have hLM (z : Z) (ω : Ω) : ‖L z ω‖ ≤ M := by
    change ‖K (z.1 - z.2) * physicalHeatSmoothedKernel ht (A ω) (x,z.1)‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul (hGK _) ((hKer _ _).trans (mul_le_mul_of_nonneg_left (hAb ω) hC))
      (norm_nonneg _) hG₀).trans ?_
    dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.2,hD]
  have hRM (z : Z) (ω : Ω) : ‖R z ω‖ ≤ M := by
    refine ((hKer _ _).trans (mul_le_mul_of_nonneg_left (hBb ω) hC)).trans ?_
    dsimp only [M]; linarith only [hNonneg.1,hNonneg.2.1,hD]
  have hEq (ω : Ω) : Y ω = ∫ z : Z, L z ω * R z ω := by
    let J (z : Z) := L z ω * R z ω
    have hJ : Continuous J := (((hK.comp (continuous_fst.sub continuous_snd)).mul
      ((continuous_physicalHeatSmoothedKernel ht (A ω)).comp (continuous_const.prodMk continuous_fst))).mul
      ((continuous_physicalHeatSmoothedKernel ht (B ω)).comp (continuous_snd.prodMk continuous_const)))
    change Y ω = ∫ z : Z, J z
    rw [Measure.volume_eq_prod, integral_prod _ (hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h := physicalHeatSmoothedKernel_cutoffHeatLog_contract (m := m) hr hα hα' s (A ω) (B ω) x y
    calc
      Y ω = ∫ u, ∫ v, physicalHeatSmoothedKernel ht (A ω) (x,u) * K (u - v) *
          physicalHeatSmoothedKernel ht (B ω) (v,y) := h
      _ = ∫ u, ∫ v, J (u,v) := by
        apply integral_congr_ae
        exact .of_forall fun u ↦ integral_congr_ae (.of_forall fun v ↦ by
          change _ = (K (u - v) * physicalHeatSmoothedKernel ht (A ω) (x,u)) *
            physicalHeatSmoothedKernel ht (B ω) (v,y)
          rw [mul_comm (K (u - v))])
  exact cumulant_eq_integral_product_cumulant (p := P) hM volume X i Y L R hX hy hXM hYM hL hR hLM hRM hEq

set_option maxHeartbeats 1500000 in
theorem physicalOrdinaryCumulant_hasDerivAt_residual {m r₀ α s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ g, Measurable (fun ω ↦ U ω g))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U t ω‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (x : I × Bool → UnitTorus) :
    let V := ordinaryEffectivePath hm r₀ U
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (V s ω) (x (i,false),x (i,true))
    let L (i : I) (u v : UnitTorus) (ω : Ω) := physicalResidualConnector m α τ (u - v) *
      physicalHeatSmoothedKernel ht (V s ω) (x (i,false),u)
    let R (i : I) (v : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (V s ω) (v,x (i,true))
    HasDerivAt (fun t ↦ physicalHeatCumulant P ht (fun _ : I ↦ V t) x)
      (∑ i, ∫ z : UnitTorus × UnitTorus, uvOrderedCumulant P (update X i (L i z.1 z.2 * R i z.2))) s := by
  intro V τ ht X L R
  let f (i : I) := physicalHeatVector ht (x (i,false))
  let g (i : I) := physicalHeatVector ht (x (i,true))
  let H := cutoffHeatLog m hr s
  have h := ordinary_tested_cumulant_derivative (p := P) hm hr hδ hM hD U hU hApply hUnit hV hH f g
  change HasDerivAt (fun t ↦ physicalHeatCumulant P ht (fun _ : I ↦ V t) x)
    (∑ i, uvOrderedCumulant P (update X i (fun ω ↦
      physicalHeatSmoothedKernel ht (V s ω * H * V s ω) (x (i,false),x (i,true))))) s at h
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply
    (hUnit s (Metric.mem_ball_self hδ))
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  have hVD (ω : Ω) : ‖V s ω‖ ≤ D := hV s (Metric.mem_ball_self hδ) ω
  let B := D + C * D
  have hB : 0 ≤ B := add_nonneg hD (mul_nonneg hC hD)
  have hDb : D ≤ B := le_add_of_nonneg_right (mul_nonneg hC hD)
  have hXb (j : I) (ω : Ω) : ‖X j ω‖ ≤ B :=
    (hKer _ _).trans ((mul_le_mul_of_nonneg_left (hVD ω) hC).trans (le_add_of_nonneg_left hD))
  exact physicalCumulant_updated_cutoffHeatLog_contract P hr hα hα' s hB X i (V s) (V s)
    (x (i,false)) (x (i,true)) (fun j ↦ measurable_kernelPair hVm (f j) (g j)) hXb hVm hVm
    (fun ω ↦ (hVD ω).trans hDb) (fun ω ↦ (hVD ω).trans hDb)

set_option maxHeartbeats 2300000 in
theorem physicalMarkedCumulant_hasDerivAt_residual {m r₀ α s δ M D : ℝ}
    (hm : 0 < m) (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ g, Measurable (fun ω ↦ U ω g))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U t ω‖ ≤ D)
    (hJ : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ t) (U ω)‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (mark : I) (x : I × Bool → UnitTorus) :
    let V := ordinaryEffectivePath hm r₀ U
    let J (t : ℝ) (ω : Ω) := effectiveMarked (cutoffGreenLog m hm r₀ t) (U ω)
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let Z (t : ℝ) (i : I) (ω : Ω) := if i = mark then J t ω else V t ω
    let X (i : I) (ω : Ω) := physicalHeatSmoothedKernel ht (Z s i ω) (x (i,false),x (i,true))
    let F (i : I) (A B : Ω → UnitTorusOperator) := ∫ p : UnitTorus × UnitTorus,
      uvOrderedCumulant P (update X i (fun ω ↦
        (physicalResidualConnector m α (cutoffTime r₀ s) (p.1 - p.2) *
          physicalHeatSmoothedKernel ht (A ω) (x (i,false),p.1)) *
          physicalHeatSmoothedKernel ht (B ω) (p.2,x (i,true))))
    HasDerivAt (fun t ↦ physicalHeatCumulant P ht (Z t) x)
      (∑ i, if i = mark then F i (J s) (V s) + F i (V s) (J s) else F i (V s) (V s)) s := by
  classical
  intro V J ht Z X F
  let f (i : I) := physicalHeatVector ht (x (i,false))
  let g (i : I) := physicalHeatVector ht (x (i,true))
  let H := cutoffHeatLog m hr s
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hVm := measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s hs)
  have hJm (u : UnitTorusL2) : Measurable (fun ω ↦ J s ω u) := by
    have hK := cutoffGreenPath_of_pos hm (cutoffTime_pos hr s)
    have h := hUnit s hs
    simp only [cutoffGreenLog,hK] at h
    simpa only [J,cutoffGreenLog,hK] using measurable_effectiveMarked_apply U hM hU hApply hm (cutoffTime_pos hr s) h u
  have hXm (i : I) : Measurable (X i) := by
    by_cases hi : i = mark
    · simpa only [X,Z,if_pos hi] using measurable_kernelPair hJm (f i) (g i)
    · simpa only [X,Z,if_neg hi] using measurable_kernelPair hVm (f i) (g i)
  obtain ⟨C,hC,hKer⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  let B₀ := 1 + D + C*D + C*(D*D*D)
  have hCDD : 0 ≤ C*(D*D*D) := by positivity
  have hCD : 0 ≤ C*D := by positivity
  have hB₀ : 1 ≤ B₀ := by dsimp only [B₀]; linarith only [hD,hCD,hCDD]
  have hDB : D ≤ B₀ := by dsimp only [B₀]; linarith only [hCD,hCDD]
  have hXB (i : I) (ω : Ω) : ‖X i ω‖ ≤ B₀ := by
    have hZB : ‖Z s i ω‖ ≤ D := by
      by_cases hi : i = mark
      · simpa only [Z,if_pos hi] using hJ s hs ω
      · simpa only [Z,if_neg hi] using hV s hs ω
    refine (hKer _ _).trans ((mul_le_mul_of_nonneg_left hZB hC).trans ?_)
    dsimp only [B₀]
    linarith only [hD,hCDD]
  let Y (i : I) (A B : Ω → UnitTorusOperator) (ω : Ω) :=
    physicalHeatSmoothedKernel ht (A ω * H * B ω) (x (i,false),x (i,true))
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hY (i : I) (A B : Ω → UnitTorusOperator) (hA : ∀ g, Measurable (fun ω ↦ A ω g))
      (hB : ∀ g, Measurable (fun ω ↦ B ω g)) : Measurable (Y i A B) := by
    change Measurable (fun ω ↦ innerSL ℂ (f i) (A ω (H (B ω (g i)))))
    exact (innerSL ℂ (f i)).measurable.comp (measurable_operator_apply_random A hA (H.measurable.comp (hB (g i))))
  have hYB (i : I) (A B : Ω → UnitTorusOperator) (hA : ∀ ω, ‖A ω‖ ≤ D) (hB : ∀ ω, ‖B ω‖ ≤ D)
      (ω : Ω) : ‖Y i A B ω‖ ≤ B₀ := by
    have hProd : ‖A ω * H * B ω‖ ≤ D * D * D := calc
      _ ≤ ‖A ω * H‖ * ‖B ω‖ := norm_mul_le _ _
      _ ≤ D * D * D := mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hA ω) (hH s hs) (norm_nonneg _) hD)) (hB ω) (norm_nonneg _) (mul_nonneg hD hD)
    refine (hKer _ _).trans ((mul_le_mul_of_nonneg_left hProd hC).trans ?_)
    dsimp only [B₀]
    linarith only [hD,hCD]
  have hF (i : I) (A B : Ω → UnitTorusOperator) (hA : ∀ g, Measurable (fun ω ↦ A ω g))
      (hB : ∀ g, Measurable (fun ω ↦ B ω g)) (hAb : ∀ ω, ‖A ω‖ ≤ D) (hBb : ∀ ω, ‖B ω‖ ≤ D) :
      uvOrderedCumulant P (update X i (Y i A B)) = F i A B :=
    physicalCumulant_updated_cutoffHeatLog_contract P hr hα hα' s (zero_le_one.trans hB₀) X i A B
      (x (i,false)) (x (i,true)) hXm hXB hA hB (fun ω ↦ (hAb ω).trans hDB) (fun ω ↦ (hBb ω).trans hDB)
  have h := marked_tested_cumulant_derivative (p := P) hm hr hδ hM hD U hU hApply hUnit hV hJ hH mark f g
  change HasDerivAt (fun t ↦ physicalHeatCumulant P ht (Z t) x)
    (∑ i, uvOrderedCumulant P (update X i (fun ω ↦ physicalHeatSmoothedKernel ht
      (if i = mark then J s ω * H * V s ω + V s ω * H * J s ω else V s ω * H * V s ω)
        (x (i,false),x (i,true))))) s at h
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = mark
  · simp only [if_pos hi]
    have hAdd : (fun ω ↦ physicalHeatSmoothedKernel ht
        (J s ω * H * V s ω + V s ω * H * J s ω) (x (i,false),x (i,true))) =
        Y i (J s) (V s) + Y i (V s) (J s) := by
      funext ω
      simp only [Y,physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,inner_add_right,Pi.add_apply]
    rw [hAdd, uvOrderedCumulant_update_add_bounded (p := P) hB₀ X i _ _ hXm
      (hY i (J s) (V s) hJm hVm) (hY i (V s) (J s) hVm hJm)
      hXB (hYB i (J s) (V s) (hJ s hs) (hV s hs)) (hYB i (V s) (J s) (hV s hs) (hJ s hs)),
      hF i (J s) (V s) hJm hVm (hJ s hs) (hV s hs), hF i (V s) (J s) hVm hJm (hV s hs) (hJ s hs)]
  · simp only [if_neg hi]
    exact hF i (V s) (V s) hVm hVm (hV s hs) (hV s hs)

end FixedMass
