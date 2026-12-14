import FixedMass.PhysicalInverseLocal
import FixedMass.ScreeningMultiplication
import PAM4D.BoundedKernelHilbertSchmidt
import PAM4D.TerminalMeanStationarity
import Mathlib.Probability.Integration

/-! Spatial averaging of the local inverse error in v9, §10.4. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance poissonTransferVolumeNegInvariant : (volume : Measure UnitTorus).IsNegInvariant :=
  torusProductVolume_isNegInvariant
local instance poissonTransferVolumeProbability : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by simpa using torusVolume4 1⟩

def shiftedTorusRegion (E : Set UnitTorus) (x : UnitTorus) : Set UnitTorus :=
  (fun y ↦ y - x) ⁻¹' E

theorem measurableSet_shiftedTorusRegion {E : Set UnitTorus} (hE : MeasurableSet E) (x : UnitTorus) :
    MeasurableSet (shiftedTorusRegion E x) := hE.preimage ((continuous_id.sub continuous_const).measurable)

def localTorusEnergy {E : Set UnitTorus} (hE : MeasurableSet E) (x : UnitTorus) (u : UnitTorusL2) : ℝ :=
  ‖restrictedTorusL2 (shiftedTorusRegion E x) (measurableSet_shiftedTorusRegion hE x) u‖ ^ 2

private theorem localTorusEnergy_integral {E : Set UnitTorus} (hE : MeasurableSet E)
    (x : UnitTorus) (u : UnitTorusL2) :
    localTorusEnergy hE x u = ∫ y : UnitTorus, (shiftedTorusRegion E x).indicator (fun z ↦ ‖u z‖ ^ 2) y := by
  rw [localTorusEnergy, ← complexL2_integral_norm_sq]
  apply integral_congr_ae
  have h : ⇑(restrictedTorusL2 (shiftedTorusRegion E x) (measurableSet_shiftedTorusRegion hE x) u)
      =ᵐ[(volume : Measure UnitTorus)] (shiftedTorusRegion E x).indicator (u : UnitTorus → ℂ) :=
    MemLp.coeFn_toLp _
  filter_upwards [h] with y hy
  rw [hy]
  by_cases hyE : y ∈ shiftedTorusRegion E x <;> simp [hyE]

theorem localTorusEnergy_le {E : Set UnitTorus} (hE : MeasurableSet E)
    (x : UnitTorus) (u : UnitTorusL2) : localTorusEnergy hE x u ≤ ‖u‖ ^ 2 := by
  rw [localTorusEnergy_integral, ← complexL2_integral_norm_sq]
  let F (z : UnitTorus) := ‖u z‖ ^ 2
  have hF : Integrable F := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  apply integral_mono (hF.indicator (measurableSet_shiftedTorusRegion hE x)) hF
  intro y
  by_cases hy : y ∈ shiftedTorusRegion E x <;> simp [hy, F, sq_nonneg]

private theorem measure_reflectedTorusRegion {E : Set UnitTorus} (hE : MeasurableSet E) (y : UnitTorus) :
    (volume : Measure UnitTorus).real ((fun x ↦ y - x) ⁻¹' E) = (volume : Measure UnitTorus).real E := by
  have h := (measurePreserving_add_left (volume : Measure UnitTorus) y).comp
    (Measure.measurePreserving_neg (volume : Measure UnitTorus))
  have h' : MeasurePreserving (fun x : UnitTorus ↦ y - x) volume volume := by
    simpa only [Function.comp_def, MeasurableEquiv.coe_addLeft, sub_eq_add_neg] using h
  exact congrArg ENNReal.toReal (h'.measure_preimage hE.nullMeasurableSet)

theorem integral_localTorusEnergy {E : Set UnitTorus} (hE : MeasurableSet E) (u : UnitTorusL2) :
    (∫ x : UnitTorus, localTorusEnergy hE x u) = (volume : Measure UnitTorus).real E * ‖u‖ ^ 2 := by
  let F (y : UnitTorus) := ‖u y‖ ^ 2
  let S : Set (UnitTorus × UnitTorus) := (fun z ↦ z.2 - z.1) ⁻¹' E
  have hS : MeasurableSet S := hE.preimage ((continuous_snd.sub continuous_fst).measurable)
  have hF : Integrable F := (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hMap : Measure.map (Prod.snd : UnitTorus × UnitTorus → UnitTorus)
      ((volume : Measure UnitTorus).prod volume) = volume := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hInt : Integrable (uncurry fun x y ↦ S.indicator (F ∘ Prod.snd) (x, y))
      ((volume : Measure UnitTorus).prod volume) := by
    change Integrable (S.indicator (F ∘ Prod.snd)) _
    rw [← hMap] at hF
    exact (hF.comp_measurable measurable_snd).indicator hS
  have hFix (y : UnitTorus) :
      (∫ x : UnitTorus, S.indicator (F ∘ Prod.snd) (x, y)) = (volume : Measure UnitTorus).real E * F y := by
    change (∫ x : UnitTorus, ((fun z ↦ y - z) ⁻¹' E).indicator (fun _ ↦ F y) x) = _
    have hM : MeasurableSet ((fun x : UnitTorus ↦ y - x) ⁻¹' E) :=
      hE.preimage ((continuous_const.sub continuous_id).measurable)
    rw [integral_indicator hM, integral_const, smul_eq_mul]
    change ((volume : Measure UnitTorus).restrict _ Set.univ).toReal * F y = _
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← Measure.real,
      measure_reflectedTorusRegion hE y]
  simp_rw [localTorusEnergy_integral]
  change (∫ x : UnitTorus, ∫ y : UnitTorus, S.indicator (F ∘ Prod.snd) (x, y)) = _
  rw [integral_integral_swap hInt]
  simp_rw [hFix, integral_const_mul, show (∫ y : UnitTorus, F y) = _ from complexL2_integral_norm_sq u]

private theorem measurable_restrictedTorusL2 {E : Set UnitTorus} (hE : MeasurableSet E) :
    Measurable (fun z : UnitTorus × UnitTorusL2 ↦
      restrictedTorusL2 (shiftedTorusRegion E z.1) (measurableSet_shiftedTorusRegion hE z.1) z.2) := by
  let a (z : UnitTorus × UnitTorus) : ℂ := E.indicator (fun _ ↦ 1) (z.2 - z.1)
  have ha : Measurable a := (measurable_const.indicator hE).comp
    ((continuous_snd.sub continuous_fst).measurable)
  have hB (z : UnitTorus × UnitTorus) : ‖a z‖ ≤ 1 := by
    by_cases hz : z.2 - z.1 ∈ E <;> simp [a, hz]
  let A (x : UnitTorus) := boundedTorusMultiplication
    (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun y ↦ hB (x, y)))
  have hA : ∀ u, Measurable (fun x ↦ A x u) :=
    measurable_boundedTorusMultiplication_apply a ha hB
  have hJoint : Measurable (fun z : UnitTorus × UnitTorusL2 ↦ A z.1 z.2) :=
    measurable_operator_apply_random (fun z : UnitTorus × UnitTorusL2 ↦ A z.1)
      (fun u ↦ (hA u).comp measurable_fst) measurable_snd
  convert hJoint using 1
  funext z
  apply Lp.ext
  have hRestrict : ⇑(restrictedTorusL2 (shiftedTorusRegion E z.1)
        (measurableSet_shiftedTorusRegion hE z.1) z.2) =ᵐ[(volume : Measure UnitTorus)]
      (shiftedTorusRegion E z.1).indicator (z.2 : UnitTorus → ℂ) := MemLp.coeFn_toLp _
  filter_upwards [hRestrict, boundedTorusMultiplication_coe
    (ha.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall (fun y ↦ hB (z.1, y))) z.2] with y hR hMul
  rw [hR, show A z.1 z.2 y = _ from hMul]
  by_cases hy : y - z.1 ∈ E <;> simp [a, shiftedTorusRegion, hy]

theorem measurable_localTorusEnergy {E : Set UnitTorus} (hE : MeasurableSet E) :
    Measurable (fun z : UnitTorus × UnitTorusL2 ↦ localTorusEnergy hE z.1 z.2) :=
  (continuous_norm.pow 2).measurable.comp (measurable_restrictedTorusL2 hE)

set_option maxHeartbeats 600000 in
private theorem measurable_localTorusEnergy_random {Ω : Type*} [MeasurableSpace Ω]
    {E : Set UnitTorus} (hE : MeasurableSet E) (u : Ω → UnitTorusL2) (hu : Measurable u) :
    Measurable (fun z : UnitTorus × Ω ↦ localTorusEnergy hE z.1 (u z.2)) := by
  let pair (z : UnitTorus × Ω) := (z.1, u z.2)
  have hPair : Measurable pair := measurable_fst.prodMk (hu.comp measurable_snd)
  change Measurable ((fun z : UnitTorus × UnitTorusL2 ↦ localTorusEnergy hE z.1 z.2) ∘ pair)
  exact (measurable_localTorusEnergy hE).comp hPair

set_option maxHeartbeats 600000 in
theorem integral_expected_localTorusEnergy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set UnitTorus} (hE : MeasurableSet E)
    (u : Ω → UnitTorusL2) (hu : Measurable u) (hu2 : Integrable (fun sample ↦ ‖u sample‖ ^ 2) P) :
    (∫ x : UnitTorus, ∫ sample, localTorusEnergy hE x (u sample) ∂P) =
      (volume : Measure UnitTorus).real E * (∫ sample, ‖u sample‖ ^ 2 ∂P) := by
  have hMeas := measurable_localTorusEnergy_random hE u hu
  have hMap : Measure.map (Prod.snd : UnitTorus × Ω → Ω)
      ((volume : Measure UnitTorus).prod P) = P := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hInt : Integrable (uncurry fun x sample ↦ localTorusEnergy hE x (u sample))
      ((volume : Measure UnitTorus).prod P) := by
    have hRef := hu2
    rw [← hMap] at hRef
    refine (hRef.comp_measurable measurable_snd).mono' hMeas.aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact localTorusEnergy_le hE z.1 (u z.2)
  rw [integral_integral_swap hInt]
  simp_rw [integral_localTorusEnergy hE, integral_const_mul]

set_option maxHeartbeats 800000 in
theorem integral_expected_rareLocalTorusEnergy_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Set UnitTorus} (hE : MeasurableSet E)
    (u : Ω → UnitTorusL2) (hu : Measurable u) {D : UnitTorus → Set Ω}
    (hD : MeasurableSet {z : UnitTorus × Ω | z.2 ∈ D z.1}) {q B : ℝ} (hq : 0 ≤ q)
    (hqD : ∀ x, P.real (D x) ≤ q) (hB : ∀ sample, ‖u sample‖ ^ 2 ≤ B)
    (hInd : ∀ x, IndepFun ((D x).indicator (fun _ : Ω ↦ (1 : ℝ))) u P) :
    (∫ x : UnitTorus, ∫ sample,
      (D x).indicator (fun _ ↦ (1 : ℝ)) sample * localTorusEnergy hE x (u sample) ∂P) ≤
      q * (volume : Measure UnitTorus).real E * B := by
  let R (x : UnitTorus) (sample : Ω) := localTorusEnergy hE x (u sample)
  let A (x : UnitTorus) (sample : Ω) := (D x).indicator (fun _ ↦ (1 : ℝ)) sample
  have hR : Measurable (uncurry R) := measurable_localTorusEnergy_random hE u hu
  have hA : Measurable (uncurry A) := measurable_const.indicator hD
  have hR0 (x : UnitTorus) : 0 ≤ R x := fun sample ↦ sq_nonneg _
  have hAx (x : UnitTorus) : MeasurableSet (D x) := hD.preimage
    (measurable_const.prodMk measurable_id : Measurable (fun a : Ω ↦ (x, a)))
  have hIndInt (x : UnitTorus) : (∫ sample, A x sample * R x sample ∂P) =
      P.real (D x) * (∫ sample, R x sample ∂P) := by
    let b (z : UnitTorus × UnitTorusL2) := localTorusEnergy hE z.1 z.2
    let t (v : UnitTorusL2) := (x, v)
    have ht : Measurable t := measurable_const.prodMk measurable_id
    have hLocal : Measurable (b ∘ t) := (measurable_localTorusEnergy hE).comp ht
    have hI : IndepFun (A x) (R x) P := (hInd x).comp measurable_id hLocal
    let p (sample : Ω) := (x, sample)
    have hp : Measurable p := measurable_const.prodMk measurable_id
    have hAm : Measurable (uncurry A ∘ p) := hA.comp hp
    have hRm : Measurable (uncurry R ∘ p) := hR.comp hp
    have hAm' : AEMeasurable (A x) P := hAm.aemeasurable
    have hRm' : AEMeasurable (R x) P := hRm.aemeasurable
    have hA0' : 0 ≤ A x := fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hMul := hI.integral_mul_of_nonneg hA0' (hR0 x) hAm' hRm'
    change (∫ sample, A x sample * R x sample ∂P) = _ at hMul
    rw [hMul]
    simp only [A, integral_indicator (hAx x), integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ]
  have hRle (x : UnitTorus) (sample : Ω) : R x sample ≤ B :=
    (localTorusEnergy_le hE x (u sample)).trans (hB sample)
  have hA0 (x : UnitTorus) (sample : Ω) : 0 ≤ A x sample := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hA1 (x : UnitTorus) (sample : Ω) : A x sample ≤ 1 := by
    by_cases h : sample ∈ D x <;> simp [A, h]
  have hInt (F : UnitTorus → Ω → ℝ) (hFn : Measurable (uncurry F)) (b : ℝ)
      (hBound : ∀ x sample, 0 ≤ F x sample ∧ F x sample ≤ b) :
      Integrable (fun x : UnitTorus ↦ ∫ sample, F x sample ∂P) := by
    have hProd : Integrable (uncurry F) ((volume : Measure UnitTorus).prod P) :=
      (integrable_const b).mono' hFn.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        change ‖F z.1 z.2‖ ≤ b
        rw [Real.norm_eq_abs, abs_of_nonneg (hBound z.1 z.2).1]
        exact (hBound z.1 z.2).2)
    exact hProd.integral_prod_left
  have hAR := hInt (fun x sample ↦ A x sample * R x sample) (hA.mul hR) B
    (fun x sample ↦ ⟨mul_nonneg (hA0 x sample) (hR0 x sample),
      (mul_le_of_le_one_left (hR0 x sample) (hA1 x sample)).trans (hRle x sample)⟩)
  have hRint := hInt R hR B (fun x sample ↦ ⟨hR0 x sample, hRle x sample⟩)
  have hSq : Integrable (fun sample ↦ ‖u sample‖ ^ 2) P :=
    (integrable_const B).mono' ((continuous_norm.pow 2).measurable.comp hu).aestronglyMeasurable
      (Eventually.of_forall fun sample ↦ by
        change ‖(‖u sample‖ : ℝ) ^ 2‖ ≤ B
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u sample‖)]
        exact hB sample)
  have hBsq : (∫ sample, ‖u sample‖ ^ 2 ∂P) ≤ B := by
    simpa using integral_mono hSq (integrable_const B) hB
  calc
    _ ≤ ∫ x : UnitTorus, q * (∫ sample, R x sample ∂P) :=
      integral_mono hAR (hRint.const_mul q) (fun x ↦ (hIndInt x).trans_le
        (mul_le_mul_of_nonneg_right (hqD x) (integral_nonneg (hR0 x))))
    _ = q * (volume : Measure UnitTorus).real E * (∫ sample, ‖u sample‖ ^ 2 ∂P) := by
      rw [integral_const_mul, integral_expected_localTorusEnergy hE u hu hSq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBsq (mul_nonneg hq ENNReal.toReal_nonneg)

end FixedMass
