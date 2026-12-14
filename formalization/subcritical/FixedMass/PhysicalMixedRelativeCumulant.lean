import FixedMass.PhysicalMixedCumulantFarGeometry
import FixedMass.PhysicalCumulantMeasurability
import FixedMass.PhysicalEffectiveKernelReal
import FixedMass.CumulantCrudeGeometry

/-! Weighted relative cumulants of the literal terminal V and Z slots. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance physicalMixedRelativeCumulant_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P] {n : ℕ}

def physicalMixedSlotChoice (isNoise : I → Bool) : I → Fin 2 :=
  fun i ↦ if isNoise i then 1 else 0

omit [Fintype I] [IsProbabilityMeasure P] in
theorem measurable_physicalMixedVZOperators_apply
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m τ B : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius)
    (i : Fin 2) (f : UnitTorusL2) :
    Measurable (fun p ↦ physicalMixedVZOperators φ W m τ hm hτ hB strength ε counterterm q i p f) := by
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
  fin_cases i
  · exact measurable_fst.comp (U.measurable_effectiveAction m τ hm hτ f)
  · exact (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous.measurable.comp
      (torusMultiplicationCLM.continuous.measurable.comp
        (measurable_const.smul ((φ.measurable_sample W ε).comp measurable_fst)))

omit [Fintype I] [IsProbabilityMeasure P] in
theorem physicalMixedHeatSlot_real
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ r t B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < t) (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (q : Fin n → ScreeningRadius)
    (p : Ω × (Fin n → UnitTorusCandidate)) (i : Fin 2) (x y : UnitTorus) :
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    physicalScreeningGapAt m hm hr δ (U.operator p) →
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
    let X := physicalHeatSmoothedKernel ht (V i p) (x,y)
    (X.re : ℂ) = X := by
  intro U hGap V X
  fin_cases i
  · exact physicalHeatSmoothedKernel_effectivePotential_real hm hδ hr ht U p hGap x y
  · change ((physicalHeatSmoothedKernel ht (torusMultiplication ((coupling strength ε : ℂ) • φ.sample W ε p.1))
      (x,y)).re : ℂ) = physicalHeatSmoothedKernel ht
      (torusMultiplication ((coupling strength ε : ℂ) • φ.sample W ε p.1)) (x,y)
    rw [physicalHeatSmoothedKernel_microscopicNoise_real, Complex.ofReal_re]

theorem physicalMixedHeatCumulant_eq_realSlots
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ r t B : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hr : 0 < r) (ht : 0 < t) (hB : 0 ≤ B)
    (strength ε counterterm L : ℝ) (q : Fin n → ScreeningRadius)
    (choice : I → Fin 2) (z : I × Bool → UnitTorus) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
    physicalHeatCumulant μ ht (V ∘ choice) z =
      uvOrderedCumulant μ (fun i p ↦
        ((physicalHeatSmoothedKernel ht (V (choice i) p) (z (i,false), z (i,true))).re : ℂ)) := by
  intro μ U hGap V
  classical
  have hReal : ∀ᵐ p ∂μ, ∀ i : I,
      physicalHeatSmoothedKernel ht (V (choice i) p) (z (i,false), z (i,true)) =
        ((physicalHeatSmoothedKernel ht (V (choice i) p) (z (i,false), z (i,true))).re : ℂ) :=
    hGap.mono fun p hp i ↦
      (physicalMixedHeatSlot_real φ W hm hδ hr ht hB strength ε counterterm q p (choice i) _ _ hp).symm
  unfold physicalHeatCumulant uvOrderedCumulant
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  exact integral_congr_ae (hReal.mono fun _ h ↦ Finset.prod_congr rfl fun i _ ↦ h i.1)

private theorem mixedRelative_scale_eq {r : ℝ} {ell : ℕ} (hr : 0 < r)
    (e : I × Bool ≃ Fin (ell + 1)) (hCard : 2 ≤ Fintype.card I) :
    (r^6)^Fintype.card I / r^(4*ell) = (r^(2*Fintype.card I-4))⁻¹ := by
  have hEll : Fintype.card I * 2 = ell + 1 := by
    simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using Fintype.card_congr e
  have hPow : 6*Fintype.card I + (2*Fintype.card I-4) = 4*ell := by omega
  rw [← pow_mul, ← hPow, pow_add]
  field_simp [hr.ne']

set_option maxHeartbeats 1500000 in
theorem exists_physicalRelativeMixedCumulant_weighted_crude
    {m δ α A : ℝ} {ell : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hCard : 2 ≤ Fintype.card I) (e : I × Bool ≃ Fin (ell + 1)) :
    ∃ Bz C γ : ℝ, 0 ≤ Bz ∧ 0 ≤ C ∧ 0 < γ ∧
      ∀ {n : ℕ} (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
        {Bclamp Bv ε r T : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr : 0 < r),
      r ≤ 1 → 2 * Real.pi * r ≤ 1 → 4 * (α * r ^ 2) ≤ 1 → 0 ≤ Bv → 0 ≤ T →
      ∀ (strength counterterm L : ℝ) (q : Fin n → ScreeningRadius),
      |coupling strength ε| ≤ 1 → screeningScheduleInputReach q + ε * φ.radius ≤ A * r →
      ∀ (isNoise : I → Bool),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε counterterm q
        ∘ physicalMixedSlotChoice isNoise
      (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
      (∀ a : UnitTorus, Integrable (fun p ↦ physicalRoughKernelSupremum ht r
        (effectivePotential K (U.operator p)) a ^ Fintype.card I) μ) →
      (∀ a : UnitTorus, (∫ p, physicalRoughKernelSupremum ht r
        (effectivePotential K (U.operator p)) a ^ Fintype.card I ∂μ) ≤
          (Bv * |coupling strength ε|) ^ Fintype.card I) →
      (∫ z, uvScaledExteriorWeight r 8 z * ‖physicalRelativeCumulant μ ht V e z‖) ≤
        r^(2*Fintype.card I-4) *
          ((16 : ℝ)^ell * T^(4*ell) * (1+2*T)^8 *
            (cumulantWeightSum I * (max Bv Bz)^Fintype.card I * |coupling strength ε|^Fintype.card I) +
            C * Real.exp (-(γ*T/4))) := by
  have hCard₀ : 0 < Fintype.card I := by omega
  obtain ⟨D,γ,hD,hγ,hDecay⟩ := exists_scaledPhysicalMixedCumulant_exponential_endpoint_distance
    (P := P) (I := I) hm hδ hα hα₁ hA hCard₀
  obtain ⟨Bz,hBz,hNear⟩ := exists_norm_scaledPhysicalMixedHeatCumulant_le_near
    (P := P) (I := I) hα hCard₀
  obtain ⟨C,hC,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hγ ell
  refine ⟨Bz,C*D,γ,hBz,mul_nonneg hC hD,hγ,?_⟩
  intro n φ W Bclamp Bv ε r T hBclamp hε hr hr₁ hπr hTime hBv hT strength counterterm L q hg hPad
    isNoise μ U K ht V hGap hInt hMoment
  let F := physicalRelativeCumulant μ ht V e
  let d := (r^6)^Fintype.card I
  let g := coupling strength ε
  let M := cumulantWeightSum I * (max Bv Bz)^Fintype.card I * |g|^Fintype.card I
  have hd : 0 < d := by dsimp only [d]; positivity
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (cumulantWeightSum_nonneg I)
    (pow_nonneg (hBv.trans (le_max_left _ _)) _)) (pow_nonneg (abs_nonneg _) _)
  have hF : Measurable F := measurable_physicalRelativeCumulant μ ht V e fun i f ↦
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hBclamp strength ε counterterm q
      (physicalMixedSlotChoice isNoise i) f
  let a (z : Fin ell → UnitTorus) (i : I) := Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e (i,false))
  let b (z : Fin ell → UnitTorus) (i : I) := Fin.cons (α := fun _ ↦ UnitTorus) 0 z (e (i,true))
  have hScaled (z : Fin ell → UnitTorus) :
      (d : ℂ) * F z = uvOrderedCumulant μ
        (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (a z i) (b z i)) := by
    have hSlots : (fun i ↦ scaledPhysicalMixedHeatSlot φ W ε g hm hr hα U (isNoise i) (a z i) (b z i)) =
        fun i p ↦ (↑(r^6) : ℂ) * physicalHeatSmoothedKernel ht (V i p) (a z i,b z i) := by
      funext i p
      cases hi : isNoise i <;> simp [scaledPhysicalMixedHeatSlot, hi, scaledEffectiveKernelSlot,
        scaledMicroscopicNoiseKernelSlot,V,physicalMixedSlotChoice,physicalMixedVZOperators,U,g]
    rw [hSlots, uvOrderedCumulant_mul_slots, Finset.prod_const, Finset.card_univ, ← Complex.ofReal_pow]
    rfl
  have hNear' (z : Fin ell → UnitTorus) : ‖(d : ℂ) * F z‖ ≤ M := by
    rw [hScaled]
    exact hNear φ W hm hr hε hBv (by linarith only [hTime]) L q U isNoise (a z) (b z) hInt hMoment
  have hFar' (z : Fin ell → UnitTorus) : ‖(d : ℂ) * F z‖ ≤
      D * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r))) := by
    let x := Fin.cons (α := fun _ ↦ UnitTorus) 0 z
    obtain ⟨p,_,hp⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      (fun p : Fin (ell+1) × Fin (ell+1) ↦ dist (x p.1) (x p.2))
    have hAt (j : Fin (ell+1)) :
        (if (e.symm j).2 then b z (e.symm j).1 else a z (e.symm j).1) = x j := by
      have h := e.apply_symm_apply j
      generalize hj : e.symm j = u at *
      rcases u with ⟨i,s⟩
      cases s <;> simpa [a,b,x] using congrArg x h
    have h := hDecay φ W hBclamp hε hr hr₁ hπr hTime strength counterterm L q hg hPad
      (a z) (b z) isNoise (e.symm p.1) (e.symm p.2) hGap
    rw [hAt,hAt, ← hp] at h
    rw [hScaled]
    simpa only [uvVertexDiameter, x, neg_mul] using h
  have hi := hIntegral hr hT hM hD (fun z ↦ (d : ℂ) * F z) (measurable_const.mul hF) hNear' hFar'
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le] at hi
  have hIntEq : (∫ z, uvScaledExteriorWeight r 8 z * (d * ‖F z‖)) =
      d * (∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm (uvScaledExteriorWeight r 8 z) d ‖F z‖)
  rw [hIntEq] at hi
  have hR : 0 < r ^ (4 * ell) := pow_pos hr _
  have hRatio : d / r ^ (4 * ell) * (∫ z, uvScaledExteriorWeight r 8 z * ‖F z‖) ≤
      (16 : ℝ)^ell * T^(4*ell) * (1+2*T)^8 * M + C*D * Real.exp (-(γ*T/4)) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hR).2 (hi.trans_eq (mul_comm _ _))
  rw [mixedRelative_scale_eq hr e hCard, ← div_eq_inv_mul] at hRatio
  exact ((div_le_iff₀ (pow_pos hr _)).1 hRatio).trans_eq (mul_comm _ _)

end FixedMass
