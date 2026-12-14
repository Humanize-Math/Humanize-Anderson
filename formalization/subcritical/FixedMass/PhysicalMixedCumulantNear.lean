import FixedMass.PhysicalMixedKernelSlot

/-! Near bounds from the physical rough moments and same-noise Gaussian slots. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedCumulantNear_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

def scaledPhysicalMixedHeatSlot (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g : ℝ) {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α)
    (U : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate))) (isNoise : Bool) (x y : UnitTorus)
    (p : Ω × (Fin n → UnitTorusCandidate)) : ℂ :=
  if isNoise then scaledMicroscopicNoiseKernelSlot φ W ε g r (mul_pos hα (sq_pos_of_pos hr)) x y p.1
  else scaledEffectiveKernelSlot hm hr hα U x y p

theorem measurable_scaledPhysicalMixedHeatSlot (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (ε g : ℝ) {m r α : ℝ} (hm : 0 < m) (hr : 0 < r) (hα : 0 < α)
    (U : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate))) (isNoise : Bool) (x y : UnitTorus) :
    Measurable (scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U isNoise x y) := by
  cases isNoise
  · exact measurable_scaledEffectiveKernelSlot hm hr hα U x y
  · exact (measurable_scaledMicroscopicNoiseKernelSlot φ W ε g r (mul_pos hα (sq_pos_of_pos hr)) x y).comp measurable_fst

theorem measurePreserving_physicalMixedHeatSlot_fst [IsProbabilityMeasure P] (L : ℝ) (q : Fin n → ScreeningRadius) :
    MeasurePreserving (Prod.fst : Ω × (Fin n → UnitTorusCandidate) → Ω) (physicalScreeningProductLaw P L q) P := by
  let ν := Measure.pi fun i : Fin n ↦ poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)
  letI : ∀ i : Fin n, IsProbabilityMeasure (poissonCandidates unitTorusMarkedCentreLaw ((q i).poissonRate L)) :=
    fun _ ↦ inferInstance
  letI : IsProbabilityMeasure ν := Measure.pi.instIsProbabilityMeasure _
  refine ⟨measurable_fst, ?_⟩
  change (P.prod ν).map Prod.fst = P
  rw [Measure.map_fst_prod, measure_univ, one_smul]

set_option maxHeartbeats 850000 in
theorem exists_norm_scaledPhysicalMixedHeatCumulant_le_near [IsProbabilityMeasure P] {I : Type*} [Fintype I]
    {α : ℝ} (hα : 0 < α) (hCard : 0 < Fintype.card I) :
    ∃ Bz : ℝ, 0 ≤ Bz ∧ ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r ε g Bv : ℝ} (hm : 0 < m) (hr : 0 < r) (_hε : 0 < ε) (_hBv : 0 ≤ Bv), α*r^2 ≤ 1 →
      ∀ (L : ℝ) (q : Fin n → ScreeningRadius) (U : ScreeningPotentialSection (Ω × (Fin n → UnitTorusCandidate)))
        (isNoise : I → Bool) (x y : I → UnitTorus),
      let μ := physicalScreeningProductLaw P L q
      let _t := α*r^2
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V p := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator p)
      (∀ a, Integrable (fun p ↦ physicalRoughKernelSupremum ht r (V p) a ^ Fintype.card I) μ) →
      (∀ a, (∫ p, physicalRoughKernelSupremum ht r (V p) a ^ Fintype.card I ∂μ) ≤ (Bv * |g|) ^ Fintype.card I) →
      ‖uvOrderedCumulant μ (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (x i) (y i))‖ ≤
        cumulantWeightSum I * (max Bv Bz) ^ Fintype.card I * |g| ^ Fintype.card I := by
  obtain ⟨C,hC,hZ⟩ := exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_le (P := P) hα
  let Bz := C * Real.sqrt (2 * Fintype.card I)
  have hBz : 0 ≤ Bz := mul_nonneg hC (Real.sqrt_nonneg _)
  refine ⟨Bz,hBz,?_⟩
  intro n φ W m r ε g Bv hm hr hε hBv ht₁ L q U isNoise x y μ t ht V hInt hMom
  let X (i : I) := scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (x i) (y i)
  let C := max Bv Bz * |g|
  have hC : 0 ≤ C := mul_nonneg (hBv.trans (le_max_left _ _)) (abs_nonneg _)
  have hX (i : I) : Measurable (X i) := measurable_scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (x i) (y i)
  have hLp (i : I) : eLpNorm (X i) (Fintype.card I) μ ≤ ENNReal.ofReal C := by
    cases hi : isNoise i
    · let Z (p : Ω × (Fin n → UnitTorusCandidate)) := physicalHeatSmoothedKernel ht (V p) (x i,y i)
      have hN := physicalHeatSmoothedKernel_eLpNorm_le_of_rough_moment μ ht hr (mul_nonneg hBv (abs_nonneg g)) V
        (x i) (y i) hCard (hInt _) (hMom _)
      have hEq : X i = (↑(r^6) : ℂ) • Z := by
        funext p
        simp only [X, scaledPhysicalMixedHeatSlot, hi, Bool.false_eq_true, if_false, scaledEffectiveKernelSlot, Z,
          Pi.smul_apply, smul_eq_mul, V, ht]
      rw [hEq, eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr.le 6)]
      refine (mul_le_mul_left' hN _).trans ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 6)]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · let Z := scaledMicroscopicNoiseKernelSlot φ W ε g r ht (x i) (y i)
      have hEq : X i = Z ∘ Prod.fst := by
        funext p
        simp only [X, scaledPhysicalMixedHeatSlot, hi, if_true, Z, Function.comp_apply, ht]
      rw [hEq, eLpNorm_comp_measurePreserving (measurable_scaledMicroscopicNoiseKernelSlot φ W ε g r ht (x i) (y i)).aestronglyMeasurable
        (measurePreserving_physicalMixedHeatSlot_fst (P := P) L q)]
      refine (hZ φ W hε hr ht₁ g (x i) (y i) _).trans (ENNReal.ofReal_le_ofReal ?_)
      have he : Real.exp (-(dist (x i) (y i) ^ 2) / (32*t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by dsimp [t]; positivity))
      exact (mul_le_of_le_one_right (mul_nonneg hBz (abs_nonneg g)) he).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg g))
  refine (norm_uvOrderedCumulant_le_of_slotLpBounds X hX (fun _ ↦ C) (fun _ ↦ hC) hLp).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, show C ^ Fintype.card I = (max Bv Bz) ^ Fintype.card I * |g| ^ Fintype.card I by simp [C,mul_pow], mul_assoc]

end FixedMass
