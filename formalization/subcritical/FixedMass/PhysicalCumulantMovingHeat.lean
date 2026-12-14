import FixedMass.PhysicalGeneratorMeasurable
import FixedMass.PhysicalMovingHeatVector
import FixedMass.PhysicalCumulantTransport
import FixedMass.PhysicalArityProfile

/-! Joint measurability of a frozen physical cumulant when the test
heat moves with the observation clock. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalCumulantMovingHeatUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem measurable_diagonal_density_family {T : Type*} [MeasurableSpace T]
    [Sub T] [MeasurableSub₂ T] (μ : Measure T) [SFinite μ]
    (k : ℝ × T → ℝ) (hk : Measurable k) (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → T) ↦ ∫ y, k (z.1,y)*∏ j,k (z.1,z.2 j-y) ∂μ) := by
  let Z := Fin n → T
  let Y := (ℝ × Z) × T
  let A (p : Y) := k (p.1.1,p.2)*∏ j,k (p.1.1,p.1.2 j-p.2)
  have ht : Measurable (fun p : Y ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hx : Measurable (fun p : Y ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hy : Measurable (fun p : Y ↦ p.2) := measurable_snd
  have hProd (j : Fin n) : Measurable (fun p : Y ↦ k (p.1.1,p.1.2 j-p.2)) :=
    hk.comp (ht.prodMk (((measurable_pi_apply j).comp hx).sub hy))
  have hMain : Measurable (fun p : Y ↦ k (p.1.1,p.2)) := hk.comp (ht.prodMk hy)
  have hA : Measurable A := hMain.mul (Finset.measurable_prod _ fun j _ ↦ hProd j)
  change Measurable (fun z : ℝ × Z ↦ ∫ y : T, A (z,y) ∂μ)
  exact hA.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_compactDiagonalProfile4_time {n : ℕ} :
    Measurable (fun z : ℝ × (Fin n → UnitTorus) ↦ compactDiagonalProfile4 1 z.1 z.2) :=
  measurable_diagonal_density_family (volume : Measure UnitTorus) _
    (compactTorusHeat4_joint_measurable 1) n

set_option maxHeartbeats 1300000 in
theorem measurable_physicalHeatCumulant_fixedHeat_closedInterval {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hM : 0 ≤ M) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s)) :
    Measurable (fun z : Icc a b × (I × Bool → UnitTorus) ↦
      physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U z.1.1) z.2) := by
  let T := Icc a b × (I × Bool → UnitTorus)
  let W := Icc a b × Ω
  let V (q : W) := ordinaryEffectivePath hm r₀ U q.1.1 q.2
  let F (i : I) (z : T) (ω : Ω) := physicalHeatSmoothedKernel ht (V (z.1,ω)) (z.2 (i,false),z.2 (i,true))
  have hV (f : UnitTorusL2) : Measurable (fun q ↦ V q f) :=
    measurable_ordinaryEffectivePath_apply_closedInterval hm hr hM U hU hApply hUnit f
  have hF (i : I) : Measurable (uncurry (F i)) := by
    let b (q : T × Ω) : (UnitTorus × UnitTorus) × W :=
      ((q.1.2 (i,false),q.1.2 (i,true)),(q.1.1,q.2))
    have hX (k : Bool) : Measurable (fun q : T × Ω ↦ q.1.2 (i,k)) :=
      (measurable_pi_apply (i,k)).comp (measurable_snd.comp measurable_fst)
    have hb : Measurable b := ((hX false).prodMk (hX true)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    change Measurable ((fun z : (UnitTorus × UnitTorus) × W ↦ physicalHeatSmoothedKernel ht (V z.2) z.1) ∘ b)
    exact (measurable_physicalHeatKernelField ht V hV).comp hb
  exact measurable_orderedCumulant_parameter P F hF

set_option maxHeartbeats 850000 in
theorem measurable_physicalRelativeCumulant_fixedHeat_closedInterval {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hM : 0 ≤ M) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s))
    {n : ℕ} (e : I × Bool ≃ Fin (n+1)) :
    Measurable (fun z : Icc a b × (Fin n → UnitTorus) ↦
      physicalRelativeCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U z.1.1) e z.2) := by
  let Z := Fin n → UnitTorus
  let S := Icc a b
  let A (q : S × Z) : S × (I × Bool → UnitTorus) := (q.1,Fin.cons (α := fun _ ↦ UnitTorus) 0 q.2 ∘ e)
  have hArg (i : I × Bool) : Measurable (fun z : Z ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e i)) := by
    rcases Fin.eq_zero_or_eq_succ (e i) with h | ⟨j,h⟩
    · simp only [h,Fin.cons_zero]
      exact measurable_const
    · simp only [h,Fin.cons_succ]
      exact measurable_pi_apply j
  have hA : Measurable A := measurable_fst.prodMk
    (measurable_pi_lambda _ fun i ↦ (hArg i).comp measurable_snd)
  change Measurable ((fun z : S × (I × Bool → UnitTorus) ↦
    physicalHeatCumulant P ht (fun _ : I ↦ ordinaryEffectivePath hm r₀ U z.1.1) z.2) ∘ A)
  exact (measurable_physicalHeatCumulant_fixedHeat_closedInterval (I := I) P hm hr ht
    hM U hU hApply hUnit).comp hA

set_option maxHeartbeats 450000 in
theorem measurable_physicalHeatCumulant_movingHeat_parameter {Ω I S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {t : ℝ} (ht : 0 < t) (h : S → ℝ) (hh : Measurable h) (hd : ∀ s, t < h s)
    (A : S → Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun z : S × Ω ↦ A z.1 z.2 f)) :
    Measurable (fun z : S × (I × Bool → UnitTorus) ↦
      physicalHeatCumulant P (ht.trans (hd z.1)) (fun _ : I ↦ A z.1) z.2) := by
  let T := S × (I × Bool → UnitTorus)
  let W := T × Ω
  let F (i : I) (z : T) (ω : Ω) := physicalHeatSmoothedKernel (ht.trans (hd z.1))
    (A z.1 ω) (z.2 (i,false),z.2 (i,true))
  let p (z : W) : S × Ω := (z.1.1,z.2)
  have hp : Measurable p := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let V (z : W) := A z.1.1 z.2
  have hV (f : UnitTorusL2) : Measurable (fun z ↦ V z f) := (hA f).comp hp
  have hs : Measurable (fun z : W ↦ z.1.1) := measurable_fst.comp measurable_fst
  have hF (i : I) : Measurable (uncurry (F i)) := by
    have hx (k : Bool) : Measurable (fun z : W ↦ z.1.2 (i,k)) :=
      (measurable_pi_apply (i,k)).comp (measurable_snd.comp measurable_fst)
    exact measurable_physicalHeatKernel_moving ht h hh hd hs (hx false) (hx true) V hV
  exact measurable_orderedCumulant_parameter P F hF

set_option maxHeartbeats 500000 in
theorem measurable_physicalHeatCumulant_movingHeat_closedInterval {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hM : 0 ≤ M) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s))
    (h : Icc a b → ℝ) (hh : Measurable h) (hd : ∀ s, t < h s) :
    Measurable (fun z : Icc a b × (I × Bool → UnitTorus) ↦
      physicalHeatCumulant P (ht.trans (hd z.1)) (fun _ : I ↦ ordinaryEffectivePath hm r₀ U z.1.1) z.2) := by
  let V (s : Icc a b) := ordinaryEffectivePath hm r₀ U s.1
  have hV (f : UnitTorusL2) : Measurable (fun z : Icc a b × Ω ↦ V z.1 z.2 f) :=
    measurable_ordinaryEffectivePath_apply_closedInterval hm hr hM U hU hApply hUnit f
  exact measurable_physicalHeatCumulant_movingHeat_parameter (I := I) P ht h hh hd V hV

set_option maxHeartbeats 1400000 in
theorem measurable_physicalRelativeCumulant_movingHeat_closedInterval {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    {m r₀ t a b M : ℝ} (hm : 0 < m) (hr : 0 < r₀) (ht : 0 < t)
    (hM : 0 ≤ M) (U : Ω → UnitTorusOperator) (hU : ∀ ω, ‖U ω‖ ≤ M)
    (hApply : ∀ f, Measurable (fun ω ↦ U ω f))
    (hUnit : ∀ s ∈ Icc a b, ∀ ω, IsUnit (1 - U ω * cutoffGreenLog m hm r₀ s))
    {n : ℕ} (e : I × Bool ≃ Fin (n+1)) (h : Icc a b → ℝ)
    (hh : Measurable h) (hd : ∀ s, t < h s) :
    Measurable (fun z : Icc a b × (Fin n → UnitTorus) ↦
      physicalRelativeCumulant P (ht.trans (hd z.1)) (fun _ : I ↦ ordinaryEffectivePath hm r₀ U z.1.1) e z.2) := by
  let Z := Fin n → UnitTorus
  let S := Icc a b
  let A (q : S × Z) : S × (I × Bool → UnitTorus) := (q.1,Fin.cons (α := fun _ ↦ UnitTorus) 0 q.2 ∘ e)
  have hArg (i : I × Bool) : Measurable (fun z : Z ↦ Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e i)) := by
    cases e i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact measurable_const
    | succ i => exact measurable_pi_apply i
  have hA : Measurable A := measurable_fst.prodMk
    (measurable_pi_lambda _ fun i ↦ (hArg i).comp measurable_snd)
  change Measurable ((fun z : S × (I × Bool → UnitTorus) ↦
    physicalHeatCumulant P (ht.trans (hd z.1)) (fun _ : I ↦ ordinaryEffectivePath hm r₀ U z.1.1) z.2) ∘ A)
  exact (measurable_physicalHeatCumulant_movingHeat_closedInterval (I := I) P hm hr ht
    hM U hU hApply hUnit h hh hd).comp hA

end FixedMass
