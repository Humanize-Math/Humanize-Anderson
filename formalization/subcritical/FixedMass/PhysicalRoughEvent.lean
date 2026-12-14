import FixedMass.PhysicalHeatCumulant
import FixedMass.PhysicalHeatCumulantSymmetry
import FixedMass.ScreeningPeriodicGrid
import FixedMass.TerminalGoodEvent

/-! The measurable local kernel envelope and terminal covering event,
v9, §§3.1 and 9.3. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem all_le_iff_denseSeq {X : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    (F : X → ℝ) (hF : Continuous F) (z : ℝ) :
    (∀ x, F x ≤ z) ↔ ∀ j, F (TopologicalSpace.denseSeq X j) ≤ z := by
  refine ⟨fun h j ↦ h _, fun h x ↦ ?_⟩
  have hClosed : IsClosed {y | F y ≤ z} := isClosed_le hF continuous_const
  have hSub : range (TopologicalSpace.denseSeq X) ⊆ {y | F y ≤ z} := by
    rintro _ ⟨j,rfl⟩
    exact h j
  exact hClosed.closure_subset_iff.mpr hSub ((TopologicalSpace.denseRange_denseSeq X).closure_eq ▸ mem_univ x)

theorem measurableSet_forall_continuous_le {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SeparableSpace X] [Nonempty X] (F : Ω → X → ℝ)
    (hC : ∀ ω, Continuous (F ω)) (hM : ∀ x, Measurable (fun ω ↦ F ω x)) (z : ℝ) :
    MeasurableSet {ω | ∀ x, F ω x ≤ z} := by
  let d := TopologicalSpace.denseSeq X
  have hEq : {ω | ∀ x, F ω x ≤ z} = ⋂ j, {ω | F ω (d j) ≤ z} := by
    ext ω
    simp only [mem_setOf_eq, mem_iInter]
    exact all_le_iff_denseSeq (F ω) (hC ω) z
  rw [hEq]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le (hM (d j)) measurable_const

def physicalRoughKernelEnvelope {t : ℝ} (ht : 0 < t) (r : ℝ) (V : UnitTorusOperator)
    (x y : UnitTorus) : ℝ :=
  r ^ 6 * (1 + dist x y / r) ^ 16 * ‖physicalHeatSmoothedKernel ht V (x, y)‖

theorem continuous_physicalRoughKernelEnvelope {t : ℝ} (ht : 0 < t) (r : ℝ) (V : UnitTorusOperator) :
    Continuous (uncurry (physicalRoughKernelEnvelope ht r V)) :=
  (continuous_const.mul ((continuous_const.add (continuous_dist.div_const r)).pow 16)).mul
    (continuous_physicalHeatSmoothedKernel ht V).norm

variable {Ω : Type*} [MeasurableSpace Ω]

def physicalRoughKernelGood {t : ℝ} (ht : 0 < t) (r z : ℝ) (V : Ω → UnitTorusOperator)
    (x : UnitTorus) : Set Ω :=
  {ω | ∀ x' ∈ Metric.closedBall x (2 * r), ∀ y, physicalRoughKernelEnvelope ht r (V ω) x' y ≤ z}

set_option maxHeartbeats 850000 in
theorem measurableSet_physicalRoughKernelGood_of_kernel {t r z : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V : Ω → UnitTorusOperator)
    (hV : ∀ p : UnitTorus × UnitTorus, Measurable (fun ω ↦ physicalHeatSmoothedKernel ht (V ω) p))
    (x : UnitTorus) :
    MeasurableSet (physicalRoughKernelGood ht r z V x) := by
  let E : Set (UnitTorus × UnitTorus) := Metric.closedBall x (2 * r) ×ˢ univ
  let D := ↥E
  letI : Nonempty D := ⟨⟨(x, x), ⟨Metric.mem_closedBall_self (by positivity), mem_univ _⟩⟩⟩
  let F (ω : Ω) (p : D) := physicalRoughKernelEnvelope ht r (V ω) p.1.1 p.1.2
  have hC (ω : Ω) : Continuous (F ω) := by
    change Continuous (uncurry (physicalRoughKernelEnvelope ht r (V ω)) ∘ (Subtype.val : D → UnitTorus × UnitTorus))
    exact (continuous_physicalRoughKernelEnvelope ht r (V ω)).comp continuous_subtype_val
  have hM (p : D) : Measurable (fun ω ↦ F ω p) := by
    change Measurable (fun ω : Ω ↦ (r ^ 6 * (1 + dist p.1.1 p.1.2 / r) ^ 16) *
      ‖physicalHeatSmoothedKernel ht (V ω) p.1‖)
    exact measurable_const.mul (hV p.1).norm
  have h := measurableSet_forall_continuous_le F hC hM z
  convert h using 1
  ext ω
  constructor
  · intro hω p
    exact hω p.1.1 p.2.1 p.1.2
  · intro hω x' hx' y
    exact hω ⟨(x',y),⟨hx',mem_univ _⟩⟩

theorem measurableSet_physicalRoughKernelGood {t r z : ℝ} (ht : 0 < t) (hr : 0 < r)
    (V : Ω → UnitTorusOperator) (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (x : UnitTorus) :
    MeasurableSet (physicalRoughKernelGood ht r z V x) :=
  measurableSet_physicalRoughKernelGood_of_kernel ht hr V (fun p ↦
    (innerSL ℂ (physicalHeatVector ht p.1)).measurable.comp (hV (physicalHeatVector ht p.2))) x

def physicalRoughCoverGood {I : Type*} {t : ℝ} (ht : 0 < t) (r z : ℝ)
    (V : Ω → UnitTorusOperator) (centre : I → UnitTorus) : Set Ω :=
  ⋂ i, physicalRoughKernelGood ht r z V (centre i)

omit [MeasurableSpace Ω] in
theorem physicalRoughCoverGood_pointwise {I : Type*} {t r z : ℝ} (ht : 0 < t)
    (V : Ω → UnitTorusOperator) (centre : I → UnitTorus)
    (hCover : ∀ x, ∃ i, x ∈ Metric.closedBall (centre i) (2 * r))
    {ω : Ω} (hω : ω ∈ physicalRoughCoverGood ht r z V centre) (x y : UnitTorus) :
    physicalRoughKernelEnvelope ht r (V ω) x y ≤ z := by
  obtain ⟨i,hi⟩ := hCover x
  exact (mem_iInter.mp hω i) x hi y

theorem measure_physicalRoughCoverGood_compl_le {I : Type*} [Fintype I] (P : Measure Ω)
    {t r z : ℝ} (ht : 0 < t) (V : Ω → UnitTorusOperator) (centre : I → UnitTorus) {a : ℝ≥0∞}
    (hTail : ∀ i, P (physicalRoughKernelGood ht r z V (centre i))ᶜ ≤ a) :
    P (physicalRoughCoverGood ht r z V centre)ᶜ ≤ (Fintype.card I : ℝ≥0∞) * a := by
  rw [physicalRoughCoverGood, compl_iInter]
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  exact (Finset.sum_le_sum fun i _ ↦ hTail i).trans_eq (by simp [nsmul_eq_mul])

def physicalRoughGridCount (r : ℝ) : ℕ := ⌈r⁻¹⌉₊

theorem physicalRoughGridCount_pos {r : ℝ} (hr : 0 < r) : 0 < physicalRoughGridCount r := by
  have h : r⁻¹ ≤ (physicalRoughGridCount r : ℝ) := Nat.le_ceil _
  exact_mod_cast (inv_pos.mpr hr).trans_le h

theorem physicalRoughGrid_cover {r : ℝ} (hr : 0 < r) (x : UnitTorus) :
    ∃ i : Fin 4 → Fin (physicalRoughGridCount r),
      x ∈ Metric.closedBall (unitScreeningGridCentre (physicalRoughGridCount r) i) (2 * r) := by
  let N := physicalRoughGridCount r
  obtain ⟨i,hi⟩ := unitScreeningGrid_cover (physicalRoughGridCount_pos hr) x
  have hN : 0 < (N : ℝ) := by exact_mod_cast physicalRoughGridCount_pos hr
  have hCover : 1 / (N : ℝ) ≤ 2 * r := by
    have hLo : r⁻¹ ≤ (N : ℝ) := Nat.le_ceil _
    have h := mul_le_mul_of_nonneg_right hLo hr.le
    rw [inv_mul_cancel₀ hr.ne'] at h
    apply (div_le_iff₀ hN).mpr
    nlinarith only [h, show 2 * r * (N : ℝ) = 2 * ((N : ℝ) * r) by ring]
  exact ⟨i, (Metric.closedBall_subset_closedBall hCover) hi⟩

theorem physicalRoughGrid_card_bound {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    (Fintype.card (Fin 4 → Fin (physicalRoughGridCount r)) : ℝ) ≤ 16 * r⁻¹ ^ 4 := by
  have hGrid : (physicalRoughGridCount r : ℝ) ≤ 2 * r⁻¹ := by
    have h := Nat.ceil_lt_add_one (inv_nonneg.mpr hr.le)
    have hi : 1 ≤ r⁻¹ := by simpa only [one_div] using (one_le_div hr).mpr hr₁
    change (↑⌈r⁻¹⌉₊ : ℝ) ≤ _
    linarith only [h, hi]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, ← show (2 : ℝ) ^ 4 = 16 by norm_num,
    ← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hGrid 4

theorem measure_physicalRoughGridCover_compl_le (P : Measure Ω) [IsFiniteMeasure P]
    {t r z a : ℝ} (ht : 0 < t) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 0 ≤ a)
    (V : Ω → UnitTorusOperator)
    (hTail : ∀ i, P (physicalRoughKernelGood ht r z V (unitScreeningGridCentre (physicalRoughGridCount r) i))ᶜ ≤
      ENNReal.ofReal a) :
    P.real (physicalRoughCoverGood ht r z V (unitScreeningGridCentre (physicalRoughGridCount r)))ᶜ ≤
      16 * r⁻¹ ^ 4 * a := by
  have h := measure_physicalRoughCoverGood_compl_le P ht V (unitScreeningGridCentre (physicalRoughGridCount r)) hTail
  have h₀ : (Fintype.card (Fin 4 → Fin (physicalRoughGridCount r)) : ℝ≥0∞) * ENNReal.ofReal a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have h' := (ENNReal.toReal_mono h₀ h).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal ha])
  exact h'.trans (mul_le_mul_of_nonneg_right (physicalRoughGrid_card_bound hr hr₁) ha)

set_option maxHeartbeats 1800000 in
theorem measure_physicalRoughKernelGood_eq_origin (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) {B ε t r z : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (ht : 0 < t) (hr : 0 < r) (strength C L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (a : UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε C
      (φ.sample W ε) (φ.measurable_sample W ε)) q
    let V (p : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential (cutoffGreen m τ hm hτ) (U.operator p)
    μ (physicalRoughKernelGood ht r z V a)ᶜ = μ (physicalRoughKernelGood ht r z V 0)ᶜ := by
  intro μ U V
  let E : Set (UnitTorus × UnitTorus) := Metric.closedBall 0 (2 * r) ×ˢ univ
  let D := ↥E
  letI : Nonempty D := ⟨⟨(0,0),⟨Metric.mem_closedBall_self (by positivity),mem_univ _⟩⟩⟩
  let d := TopologicalSpace.denseSeq D
  let σ (a' : UnitTorus) (p : D) : UnitTorus × UnitTorus := (a' + p.1.1, a' + p.1.2)
  have hσ (a' : UnitTorus) : Continuous (σ a') := by
    have hSub : Continuous (Subtype.val : D → UnitTorus × UnitTorus) := continuous_subtype_val
    exact (continuous_const.add (continuous_fst.comp hSub)).prodMk (continuous_const.add (continuous_snd.comp hSub))
  let F (a' : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) (p : D) :=
    physicalRoughKernelEnvelope ht r (V ω) (σ a' p).1 (σ a' p).2
  have hF (a' : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) : Continuous (F a' ω) := by
    change Continuous (uncurry (physicalRoughKernelEnvelope ht r (V ω)) ∘ σ a')
    exact (continuous_physicalRoughKernelEnvelope ht r (V ω)).comp (hσ a')
  let X (a' : UnitTorus) (ω : Ω × (Fin n → UnitTorusCandidate)) (j : ℕ) :=
    physicalHeatSmoothedKernel ht (V ω) (σ a' (d j))
  let w (j : ℕ) := r ^ 6 * (1 + dist (d j).1.1 (d j).1.2 / r) ^ 16
  let A : Set (ℕ → ℂ) := ⋂ j, {v | w j * ‖v j‖ ≤ z}
  have hA : MeasurableSet A := MeasurableSet.iInter fun j ↦
    measurableSet_le ((measurable_pi_apply j).norm.const_mul (w j)) measurable_const
  have hV := measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le
    U.operator_measurable m τ hm hτ
  have hX (a' : UnitTorus) : Measurable (X a') := measurable_pi_lambda _ fun j ↦
    (innerSL ℂ (physicalHeatVector ht (σ a' (d j)).1)).measurable.comp
      (hV (physicalHeatVector ht (σ a' (d j)).2))
  have hEq (a' : UnitTorus) : physicalRoughKernelGood ht r z V a' = (X a') ⁻¹' A := by
    ext ω
    have hFirst : ω ∈ physicalRoughKernelGood ht r z V a' ↔ ∀ p : D, F a' ω p ≤ z := by
      refine ⟨fun h p ↦ ?_, fun h x hx y ↦ ?_⟩
      · have hdist : dist (a' + p.1.1) a' = dist p.1.1 0 := by
          simpa only [add_comm a', zero_add] using dist_add_right p.1.1 0 a'
        exact h (a' + p.1.1) (Metric.mem_closedBall.mpr (hdist.trans_le (Metric.mem_closedBall.mp p.2.1))) (a' + p.1.2)
      · have hx₀ : x - a' ∈ Metric.closedBall (0 : UnitTorus) (2 * r) := by
          apply Metric.mem_closedBall.mpr
          rw [← sub_self a', dist_sub_right]
          exact Metric.mem_closedBall.mp hx
        have hxy := h ⟨(x - a',y - a'),⟨hx₀,mem_univ _⟩⟩
        simpa only [F, σ, add_comm a', sub_add_cancel] using hxy
    rw [hFirst, all_le_iff_denseSeq (F a' ω) (hF a' ω) z]
    simp only [mem_preimage, A, mem_iInter, mem_setOf_eq]
    apply forall_congr' fun j ↦ ?_
    change physicalRoughKernelEnvelope ht r (V ω) (a' + (d j).1.1) (a' + (d j).1.2) ≤ z ↔ _
    have hdist : dist (a' + (d j).1.1) (a' + (d j).1.2) = dist (d j).1.1 (d j).1.2 := by
      simpa only [add_comm a'] using dist_add_right (d j).1.1 (d j).1.2 a'
    simp only [physicalRoughKernelEnvelope, hdist, w, X, σ]
  have hLaw : μ.map (X a) = μ.map (X 0) := by
    simpa only [X, σ, zero_add] using law_physicalEffectiveHeatKernel_translate ht φ W m τ hm hτ
      hB hε strength C L q (fun j ↦ (d j).1.1) (fun j ↦ (d j).1.2) a
  rw [hEq, hEq, ← preimage_compl, ← preimage_compl, ← Measure.map_apply (hX a) hA.compl,
    ← Measure.map_apply (hX 0) hA.compl, hLaw]

end FixedMass
