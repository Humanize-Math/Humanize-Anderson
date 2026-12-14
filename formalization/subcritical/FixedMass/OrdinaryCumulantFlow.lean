import FixedMass.CumulantConnectors

/-! Literal matrix-tested ordinary cumulants in the cutoff evolution.
The Fourier connector is integrated with its actual heat weight. -/

open Finset Function MeasureTheory PAM4D
open scoped BigOperators Classical ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def kernelPair (A : UnitTorusOperator) (f g : UnitTorusL2) : ℂ := ⟪f, A g⟫_ℂ

theorem kernelPair_norm_le (A : UnitTorusOperator) (f g : UnitTorusL2) :
    ‖kernelPair A f g‖ ≤ ‖f‖ * ‖A‖ * ‖g‖ := by
  have h := (norm_inner_le_norm (𝕜 := ℂ) f (A g)).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm g) (norm_nonneg _))
  simpa only [kernelPair, mul_assoc] using h

private def kernelPairCLM (f g : UnitTorusL2) : UnitTorusOperator →L[ℝ] ℂ :=
  ((innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 g)).restrictScalars ℝ

theorem hasDerivAt_kernelPair {A : ℝ → UnitTorusOperator} {A' : UnitTorusOperator}
    {t : ℝ} (h : HasDerivAt A A' t) (f g : UnitTorusL2) :
    HasDerivAt (fun s ↦ kernelPair (A s) f g) (kernelPair A' f g) t :=
  (kernelPairCLM f g).hasFDerivAt.comp_hasDerivAt t h

theorem measurable_kernelPair {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → UnitTorusOperator} (h : ∀ g, Measurable (fun ω ↦ A ω g)) (f g : UnitTorusL2) :
    Measurable (fun ω ↦ kernelPair (A ω) f g) := (innerSL ℂ f).measurable.comp (h g)

def boundedLocalKernelField {Ω : Type*} (V : ℝ → Ω → UnitTorusOperator)
    (t δ s : ℝ) (ω : Ω) : UnitTorusOperator :=
  if s ∈ Metric.ball t δ then V s ω else 0

theorem hasDerivAt_boundedLocalKernelField {Ω : Type*}
    {V : ℝ → Ω → UnitTorusOperator} {V' : UnitTorusOperator}
    {t δ s : ℝ} {ω : Ω} (hs : s ∈ Metric.ball t δ)
    (h : HasDerivAt (fun u ↦ V u ω) V' s) :
    HasDerivAt (fun u ↦ boundedLocalKernelField V t δ u ω) V' s := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hs] with u hu
  exact if_pos hu

section Ordinary

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {p : Measure Ω} [IsProbabilityMeasure p]

set_option maxHeartbeats 750000 in
theorem testedCumulant_heat_connector {m r₀ s M : ℝ} (hr : 0 < r₀) (hM : 1 ≤ M)
    (X : I → Ω → ℂ) (i : I) (A B : Ω → UnitTorusOperator) (f g : UnitTorusL2)
    (hX : ∀ j, Measurable (X j)) (hXb : ∀ j ω, ‖X j ω‖ ≤ M)
    (hA : ∀ u, Measurable (fun ω ↦ A ω u)) (hB : ∀ u, Measurable (fun ω ↦ B ω u))
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) :
    let e := torusOperatorFourierBasis 1
    uvOrderedCumulant p (update X i (fun ω ↦ kernelPair
      (A ω * cutoffHeatLog m hr s * B ω) f g)) =
      ∫ k, uvOrderedCumulant p (update X i (fun ω ↦ kernelPair (A ω) f (e k) *
        kernelPair (B ω) (e k) g)) ∂heatConnectorMeasure m (cutoffTime r₀ s) := by
  classical
  intro e
  let l (k : Grid 4) (ω : Ω) := kernelPair (A ω) f (e k)
  let r (k : Grid 4) (ω : Ω) := kernelPair (B ω) (e k) g
  let H := cutoffHeatLog m hr s
  let Q : ℝ := 1 + ‖f‖ + ‖g‖
  let L : ℝ := Q ^ 2 * (M + M ^ 2 * ‖H‖)
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith only [norm_nonneg f, norm_nonneg g]
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ
  have hf : ‖f‖ ≤ Q := by dsimp [Q]; linarith only [norm_nonneg g]
  have hg : ‖g‖ ≤ Q := by dsimp [Q]; linarith only [norm_nonneg f]
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hTail : 0 ≤ M ^ 2 * ‖H‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hCore : Q ^ 2 * M ≤ L :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hTail) (sq_nonneg _)
  have hML : M ≤ L := by
    have hb : M ≤ Q ^ 2 * M := by
      nlinarith only [mul_nonneg hM0 (sq_nonneg (Q - 1)), mul_nonneg hM0 (sub_nonneg.mpr hQ)]
    exact hb.trans hCore
  have hL : 1 ≤ L := hM.trans hML
  have hLQ : Q * M ≤ L := by
    have hb : Q * M ≤ Q ^ 2 * M := by nlinarith only [mul_nonneg (mul_nonneg hQ0 hM0) (sub_nonneg.mpr hQ)]
    exact hb.trans hCore
  have hY : Measurable (fun ω ↦ kernelPair (A ω * H * B ω) f g) :=
    (innerSL ℂ f).measurable.comp
      (measurable_operator_apply_random A hA (H.measurable.comp (hB g)))
  have hYm (ω : Ω) : ‖kernelPair (A ω * H * B ω) f g‖ ≤ L := by
    have hP : ‖A ω * H * B ω‖ ≤ M ^ 2 * ‖H‖ := by
      calc
        _ ≤ (‖A ω‖ * ‖H‖) * ‖B ω‖ := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (M * ‖H‖) * M := mul_le_mul
          (mul_le_mul_of_nonneg_right (hAb ω) (norm_nonneg _)) (hBb ω)
          (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
        _ = _ := by ring
    refine (kernelPair_norm_le _ _ _).trans ((mul_le_mul
      (mul_le_mul hf hP (norm_nonneg _) hQ0) hg (norm_nonneg _) (by positivity)).trans ?_)
    dsimp [L]
    nlinarith only [mul_nonneg (sq_nonneg Q) hM0]
  have hLeft : Measurable (uncurry l) := by
    have h : Measurable (fun z : Ω × Grid 4 ↦ l z.2 z.1) :=
      measurable_from_prod_countable (fun k ↦ measurable_kernelPair hA f (e k))
    rw [show uncurry l = (fun z : Ω × Grid 4 ↦ l z.2 z.1) ∘ Prod.swap by rfl]
    exact h.comp (measurable_swap (α := Grid 4) (β := Ω))
  have hRight : Measurable (uncurry r) := by
    have h : Measurable (fun z : Ω × Grid 4 ↦ r z.2 z.1) :=
      measurable_from_prod_countable (fun k ↦ measurable_kernelPair hB (e k) g)
    rw [show uncurry r = (fun z : Ω × Grid 4 ↦ r z.2 z.1) ∘ Prod.swap by rfl]
    exact h.comp (measurable_swap (α := Grid 4) (β := Ω))
  have hLnorm (k : Grid 4) (ω : Ω) : ‖l k ω‖ ≤ L := by
    refine (kernelPair_norm_le _ _ _).trans ?_
    rw [e.orthonormal.norm_eq_one k, mul_one]
    exact (mul_le_mul hf (hAb ω) (norm_nonneg _) hQ0).trans hLQ
  have hRnorm (k : Grid 4) (ω : Ω) : ‖r k ω‖ ≤ L := by
    refine (kernelPair_norm_le _ _ _).trans ?_
    rw [e.orthonormal.norm_eq_one k, one_mul, mul_comm]
    exact (mul_le_mul hg (hBb ω) (norm_nonneg _) hQ0).trans hLQ
  have hEq (ω : Ω) : kernelPair (A ω * H * B ω) f g =
      ∫ k, l k ω * r k ω ∂heatConnectorMeasure m (cutoffTime r₀ s) :=
    (integral_heatConnector hr s (A ω) (B ω) f g).symm
  letI : Fact (0 < cutoffTime r₀ s) := ⟨cutoffTime_pos hr s⟩
  exact cumulant_eq_integral_product_cumulant (p := p) hL _ X i _ l r hX hY
    (fun j ω ↦ (hXb j ω).trans hML) hYm hLeft hRight hLnorm hRnorm hEq

def ordinaryEffectivePath {m : ℝ} (hm : 0 < m) (r₀ : ℝ)
    (U : Ω → UnitTorusOperator) (s : ℝ) (ω : Ω) : UnitTorusOperator :=
  effectivePotential (cutoffGreenLog m hm r₀ s) (U ω)

theorem measurable_ordinaryEffectivePath_apply {m r₀ s M : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    (U : Ω → UnitTorusOperator) (hM : 0 ≤ M) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ g, Measurable (fun ω ↦ U ω g))
    (hUnit : ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s)) (g : UnitTorusL2) :
    Measurable (fun ω ↦ ordinaryEffectivePath hm r₀ U s ω g) := by
  have hr' := cutoffTime_pos hr s
  have hK : cutoffGreenLog m hm r₀ s = cutoffGreen m (cutoffTime r₀ s) hm hr' :=
    cutoffGreenPath_of_pos hm hr'
  simp only [hK] at hUnit
  simpa only [ordinaryEffectivePath, hK] using
    measurable_effectivePotential_apply U hM hU hApply hm hr' hUnit g

theorem ordinary_tested_cumulant_derivative {m r₀ s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ g, Measurable (fun ω ↦ U ω g))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U t ω‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (f g : I → UnitTorusL2) :
    let V := ordinaryEffectivePath hm r₀ U
    let X (i : I) (t : ℝ) (ω : Ω) := kernelPair (V t ω) (f i) (g i)
    let Y (i : I) (t : ℝ) (ω : Ω) :=
      kernelPair (V t ω * cutoffHeatLog m hr t * V t ω) (f i) (g i)
    HasDerivAt (fun t ↦ uvOrderedCumulant p (fun i ↦ X i t))
      (∑ i, uvOrderedCumulant p (Function.update (fun j ↦ X j s) i (Y i s))) s := by
  intro V X Y
  let V' := boundedLocalKernelField V s δ
  let X' (i : I) (t : ℝ) (ω : Ω) := kernelPair (V' t ω) (f i) (g i)
  let Y' (i : I) (t : ℝ) (ω : Ω) :=
    kernelPair (V' t ω * cutoffHeatLog m hr t * V' t ω) (f i) (g i)
  let Q : ℝ := 1 + ∑ i, (‖f i‖ + ‖g i‖)
  let B : ℝ := Q ^ 2 * (1 + D + D ^ 3)
  have hQ : 1 ≤ Q := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hTest (i : I) : ‖f i‖ ≤ Q ∧ ‖g i‖ ≤ Q := by
    have h := Finset.single_le_sum (f := fun i ↦ ‖f i‖ + ‖g i‖)
      (fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_univ i)
    change ‖f i‖ + ‖g i‖ ≤ ∑ j, (‖f j‖ + ‖g j‖) at h
    constructor <;> dsimp only [Q] <;> linarith only [h, norm_nonneg (f i), norm_nonneg (g i)]
  have hVF (t : ℝ) (ht : t ∈ Metric.ball s δ) (v : UnitTorusL2) :
      Measurable (fun ω ↦ V t ω v) :=
    measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit t ht) v
  have hVF' (t : ℝ) (v : UnitTorusL2) : Measurable (fun ω ↦ V' t ω v) := by
    by_cases ht : t ∈ Metric.ball s δ
    · simpa only [V', boundedLocalKernelField, if_pos ht] using hVF t ht v
    · simp [V', boundedLocalKernelField, ht]
  have hY' (i : I) : Measurable (Y' i s) := by
    have h := (cutoffHeatLog m hr s).measurable.comp (hVF' s (g i))
    exact (innerSL ℂ (f i)).measurable.comp (measurable_operator_apply_random (V' s) (hVF' s) h)
  have hProd (t : ℝ) (ht : t ∈ Metric.ball s δ) (ω : Ω) :
      ‖V t ω * cutoffHeatLog m hr t * V t ω‖ ≤ D ^ 3 := by
    calc
      _ ≤ ‖V t ω * cutoffHeatLog m hr t‖ * ‖V t ω‖ := norm_mul_le _ _
      _ ≤ (D * D) * D := mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul (hV t ht ω) (hH t ht) (norm_nonneg _) hD))
        (hV t ht ω) (norm_nonneg _) (mul_nonneg hD hD)
      _ = _ := by ring
  have hBound (ω : Ω) (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) :
      ‖X' i t ω‖ ≤ B ∧ ‖Y' i t ω‖ ≤ B := by
    have hq : 0 ≤ Q := zero_le_one.trans hQ
    have h := hTest i
    simp only [X', Y', V', boundedLocalKernelField, if_pos ht]
    constructor
    · refine (kernelPair_norm_le _ _ _).trans ((mul_le_mul
        (mul_le_mul h.1 (hV t ht ω) (norm_nonneg _) hq) h.2 (norm_nonneg _) (mul_nonneg hq hD)).trans ?_)
      dsimp only [B]
      nlinarith only [mul_nonneg (sq_nonneg Q) (add_nonneg zero_le_one (pow_nonneg hD 3))]
    · refine (kernelPair_norm_le _ _ _).trans ((mul_le_mul
        (mul_le_mul h.1 (hProd t ht ω) (norm_nonneg _) hq) h.2 (norm_nonneg _)
        (mul_nonneg hq (pow_nonneg hD 3))).trans ?_)
      dsimp only [B]
      nlinarith only [mul_nonneg (sq_nonneg Q) (add_nonneg zero_le_one hD)]
  have hDeriv (ω : Ω) (t : ℝ) (ht : t ∈ Metric.ball s δ) (i : I) :
      HasDerivAt (fun u ↦ X' i u ω) (Y' i t ω) t := by
    have hDer := effective_potential_log_derivative hm hr (hUnit t ht ω)
    have hDer' := hasDerivAt_boundedLocalKernelField ht (V := V) (ω := ω) hDer
    simpa only [X', Y', V', boundedLocalKernelField, if_pos ht] using
      hasDerivAt_kernelPair hDer' (f i) (g i)
  have h := uvOrderedCumulant_hasDerivAt_dominated (P := p) X' Y' hδ
    (fun n ↦ integrable_const (B ^ n))
    (fun i t ↦ measurable_kernelPair (hVF' t) (f i) (g i)) hY' hBound hDeriv
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hAt : (fun i ↦ X' i s) = fun i ↦ X i s := by
    funext i ω
    simp only [X', X, V', boundedLocalKernelField, if_pos hs]
  have hYAt (i : I) : Y' i s = Y i s := by
    funext ω
    simp only [Y', Y, V', boundedLocalKernelField, if_pos hs]
  simp_rw [hAt, hYAt] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds hs] with t ht
  simp only [X, X', V', boundedLocalKernelField, if_pos ht]

theorem ordinary_tested_cumulant_heat_derivative {m r₀ s δ M D : ℝ} (hm : 0 < m) (hr : 0 < r₀)
    (hδ : 0 < δ) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ g, Measurable (fun ω ↦ U ω g))
    (hUnit : ∀ t ∈ Metric.ball s δ, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ t))
    (hV : ∀ t ∈ Metric.ball s δ, ∀ ω, ‖ordinaryEffectivePath hm r₀ U t ω‖ ≤ D)
    (hH : ∀ t ∈ Metric.ball s δ, ‖cutoffHeatLog m hr t‖ ≤ D)
    (f g : I → UnitTorusL2) :
    let V := ordinaryEffectivePath hm r₀ U
    let X (i : I) (t : ℝ) (ω : Ω) := kernelPair (V t ω) (f i) (g i)
    let e := torusOperatorFourierBasis 1
    HasDerivAt (fun t ↦ uvOrderedCumulant p (fun i ↦ X i t))
      (∑ i, ∫ k, uvOrderedCumulant p (update (fun j ↦ X j s) i (fun ω ↦
        kernelPair (V s ω) (f i) (e k) * kernelPair (V s ω) (e k) (g i)))
          ∂heatConnectorMeasure m (cutoffTime r₀ s)) s := by
  classical
  intro V X e
  have h := ordinary_tested_cumulant_derivative (p := p) hm hr hδ hM hD U hU hApply hUnit hV hH f g
  apply h.congr_deriv
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : s ∈ Metric.ball s δ := Metric.mem_ball_self hδ
  have hO : ∀ u, Measurable (fun ω ↦ V s ω u) :=
    measurable_ordinaryEffectivePath_apply hm hr U hM hU hApply (hUnit s hs)
  let mX (j : I) := ‖f j‖ * D * ‖g j‖
  let B : ℝ := 1 + D + ∑ j, mX j
  have hB : 1 ≤ B := by
    unfold B
    have hS : 0 ≤ ∑ j, mX j := Finset.sum_nonneg fun j _ ↦ by dsimp [mX]; positivity
    linarith only [hD, hS]
  have hDB : D ≤ B := by
    have hS : 0 ≤ ∑ j, mX j := Finset.sum_nonneg fun j _ ↦ by dsimp [mX]; positivity
    dsimp [B]
    linarith only [hS]
  have hXB (j : I) (ω : Ω) : ‖X j s ω‖ ≤ B := by
    refine (kernelPair_norm_le _ _ _).trans ?_
    calc
      _ ≤ mX j := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hV s hs ω) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ∑ k, mX k := single_le_sum (fun k _ ↦ by dsimp [mX]; positivity) (mem_univ j)
      _ ≤ B := by dsimp [B]; linarith only [hD]
  exact testedCumulant_heat_connector (p := p) (m := m) (s := s) hr hB
    (fun j ↦ X j s) i (V s) (V s) (f i) (g i)
    (fun j ↦ measurable_kernelPair hO (f j) (g j)) hXB hO hO
    (fun ω ↦ (hV s hs ω).trans hDB) (fun ω ↦ (hV s hs ω).trans hDB)

end Ordinary
end FixedMass
