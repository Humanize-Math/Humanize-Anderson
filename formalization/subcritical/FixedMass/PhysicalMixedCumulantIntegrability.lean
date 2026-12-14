import FixedMass.PhysicalMixedRelativeCumulant
import FixedMass.PhysicalTestedHeatCumulant

/-! Joint kernel moment integrability for literal V/Z fixed Fourier tests. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedCumulantIntegrability_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

private theorem memLp_prod_of_uniform_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} [IsFiniteMeasure ν] {μ : Measure Y} [IsFiniteMeasure μ]
    {p : ℕ} (hp : 0 < p) (F : X × Y → ℂ) (hF : Measurable F) {D : ℝ}
    (hBound : ∀ x, eLpNorm (fun y ↦ F (x,y)) p μ ≤ ENNReal.ofReal D) :
    MemLp F p (ν.prod μ) := by
  have hp₀ : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp₁ : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hp₂ : (p : ℝ≥0) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨hF.aestronglyMeasurable, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ hp₁).mpr ?_⟩
  simp only [ENNReal.toReal_natCast]
  rw [lintegral_prod _ (hF.enorm.pow_const _).aemeasurable]
  refine (lintegral_mono fun x ↦ ?_).trans_lt
    (show (∫⁻ _ : X, (ENNReal.ofReal D)^(p : ℝ) ∂ν) < ⊤ by
      rw [lintegral_const, ENNReal.rpow_natCast]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _))
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := fun y ↦ F (x,y)) hp₂
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast] at h
  rw [← h]
  exact ENNReal.rpow_le_rpow (hBound x) (by positivity)

set_option maxHeartbeats 1300000 in
theorem exists_physicalMixedHeatSlots_memLp_of_gap
    {m δ α r B ε : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hr : 0 < r)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2 * Real.pi * r ≤ 1)
    (hTime : 4 * (α * r ^ 2) ≤ 1) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius) (isNoise : I → Bool)
    (hCard : 0 < Fintype.card I) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
      ∘ physicalMixedSlotChoice isNoise
    (∀ i, MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin n → UnitTorusCandidate)) ↦
      physicalHeatSmoothedKernel ht (V i z.2) z.1) (Fintype.card I)
      (((volume : Measure UnitTorus).prod volume).prod μ)) ∧
      Integrable (physicalHeatCumulant μ ht V) ∧
      ∀ {ell : ℕ} (e : I × Bool ≃ Fin (ell + 1)),
        Integrable (fun z ↦ uvScaledExteriorWeight r 8 z * ‖physicalRelativeCumulant μ ht V e z‖) := by
  intro μ U hGap ht V
  let k := Fintype.card I
  let g := coupling strength ε
  let O := Ω × (Fin n → UnitTorusCandidate)
  let F (i : I) (z : (UnitTorus × UnitTorus) × O) := physicalHeatSmoothedKernel ht (V i z.2) z.1
  let X (i : I) (z : (UnitTorus × UnitTorus) × O) :=
    scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) z.1.1 z.1.2 z.2
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hV (i : I) (f : UnitTorusL2) : Measurable (fun p ↦ V i p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hB strength ε counterterm q
      (physicalMixedSlotChoice isNoise i) f
  have hF (i : I) : Measurable (F i) := measurable_physicalHeatKernelField ht (V i) (hV i)
  have hEq (i : I) : F i = (↑((r^6)⁻¹) : ℂ) • X i := by
    have hScale (z : (UnitTorus × UnitTorus) × O) : X i z = (↑(r^6) : ℂ) * F i z := by
      rcases z with ⟨⟨x,y⟩,p⟩
      cases hi : isNoise i <;> simp [X,F,scaledPhysicalMixedHeatSlot, hi, scaledEffectiveKernelSlot,
        scaledMicroscopicNoiseKernelSlot,V,physicalMixedSlotChoice,physicalMixedVZOperators,U,g]
    funext z
    have hr₆ : (r^6 : ℝ) ≠ 0 := pow_ne_zero _ hr.ne'
    rw [Pi.smul_apply, smul_eq_mul, hScale, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr₆,
      Complex.ofReal_one, one_mul]
  obtain ⟨A,γ,hA,hγ,hDecay⟩ := exists_scaledEffectiveKernelSlot_decay hm hδ hα
  obtain ⟨Z,hZ,hNoise⟩ := exists_eLpNorm_scaledMicroscopicNoiseKernelSlot_le (P := P) hα
  let C := max A (Z * Real.sqrt (2*k) * |g|)
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  have hBound (i : I) (z : UnitTorus × UnitTorus) : eLpNorm (fun p ↦ X i (z,p)) k μ ≤ ENNReal.ofReal C := by
    rcases z with ⟨x,y⟩
    cases hi : isNoise i
    · have hPoint : ∀ᵐ p ∂μ, ‖X i ((x,y),p)‖ ≤ A := hGap.mono fun p hp ↦ by
        have h := hDecay hr hr₁ hπr hTime U p hp x y
        simpa only [X,scaledPhysicalMixedHeatSlot,hi,Bool.false_eq_true,if_false] using
          h.trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (div_nonneg dist_nonneg hr.le))))
      have h := eLpNorm_le_of_ae_bound (p := (k : ℝ≥0∞)) hPoint
      have hProb : μ univ = 1 := measure_univ
      change eLpNorm (fun p ↦ X i ((x,y),p)) k μ ≤
        (μ univ)^((k : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal A at h
      rw [hProb, ENNReal.one_rpow, one_mul] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · let G := scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y
      have hX : (fun p ↦ X i ((x,y),p)) = G ∘ Prod.fst := by
        funext p
        simp only [X,scaledPhysicalMixedHeatSlot,hi,if_true,G,Function.comp_apply,ht]
      rw [hX,eLpNorm_comp_measurePreserving
        (measurable_scaledMicroscopicNoiseKernelSlot φ W ε g r ht x y).aestronglyMeasurable
          (measurePreserving_physicalMixedHeatSlot_fst (P := P) L q)]
      refine (hNoise φ W hε hr (by linarith only [hTime]) g x y k).trans (ENNReal.ofReal_le_ofReal ?_)
      have hExp : Real.exp (-(dist x y ^ 2) / (32 * (α*r^2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      exact (mul_le_of_le_one_right (by positivity : 0 ≤ Z * Real.sqrt (2*k) * |g|) hExp).trans (le_max_right _ _)
  let D := (r^6)⁻¹ * C
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 6)) hC
  have hBoundF (i : I) (z : UnitTorus × UnitTorus) : eLpNorm (fun p ↦ F i (z,p)) k μ ≤ ENNReal.ofReal D := by
    have h : (fun p ↦ F i (z,p)) = (↑((r^6)⁻¹) : ℂ) • fun p ↦ X i (z,p) := by
      funext p
      exact congrFun (hEq i) (z,p)
    rw [h,eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 6))]
    exact (mul_le_mul_left' (hBound i z) _).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
  have hCumulant (z : I × Bool → UnitTorus) : ‖physicalHeatCumulant μ ht V z‖ ≤ cumulantWeightSum I * D^k := by
    let Y (i : I) (p : O) := F i ((z (i,false), z (i,true)),p)
    have hY (i : I) : Measurable (Y i) := (hF i).comp (measurable_const.prodMk measurable_id)
    have h := norm_uvOrderedCumulant_le_of_slotLpBounds Y hY (fun _ ↦ D) (fun _ ↦ hD)
      (fun i ↦ hBoundF i (z (i,false),z (i,true)))
    rw [Finset.prod_const, Finset.card_univ] at h
    exact h
  have hMeas := measurable_physicalHeatCumulant μ ht V hV
  refine ⟨fun i ↦ memLp_prod_of_uniform_sections hCard (F i) (hF i) (hBoundF i),
    (integrable_const _).mono' hMeas.aestronglyMeasurable (ae_of_all _ hCumulant), ?_⟩
  intro ell e
  have hWeight := uvScaledExteriorWeight_continuous (n := ell) r 8 1
  obtain ⟨M,hM⟩ := (isCompact_range hWeight.norm).bddAbove
  have hMeasR := measurable_physicalRelativeCumulant μ ht V e hV
  refine (integrable_const (M * (cumulantWeightSum I * D^k))).mono'
    (hWeight.measurable.mul hMeasR.norm).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (hM (mem_range_self z)) (hCumulant (Fin.cons 0 z ∘ e)) (norm_nonneg _)
    ((norm_nonneg _).trans (hM (mem_range_self z)))

end FixedMass
