import FixedMass.PhysicalInitialHigherAtOutput
import FixedMass.PhysicalThirdDefectInitialEnvelope
import FixedMass.PhysicalThirdDefectCutoffRadius

/-! The microscopic ordinary third defect observed at any later
physical heat radius. The initial data use the actual empty prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalInitialThirdDefectUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem UnitTorusMollifier.exists_physicalInitialThirdDefect_le (φ : UnitTorusMollifier)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B A : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hα : 0 < α)
    (hc : 0 < c) (hB : 0 < B) (hA : 0 ≤ A) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {ε strength counterterm : ℝ} (hε : 0 < ε),
      ε < 1 → 0 < strength → ε*(2*(φ.radius+3)) < 1 →
      coupling strength ε ≤ 1 → B*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      (c*ε)^2 * |counterterm| ≤ A*coupling strength ε^2 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 4*(α*(c*ε)^2) ≤ 1 →
      ∀ {T : ℝ}, 0 ≤ T →
      let r₀ := c*ε
      let R := Real.exp T*r₀
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let L := logCutoff ε
      let init := clampedScreeningInitial hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm init q
      let ht := mul_pos hα (cutoffTime_pos (mul_pos hc hε) T)
      let b := physicalArityFullMass μ ht (ordinaryEffectivePath hm r₀ U.operator 0) 2
      let g := coupling strength ε
      ordinaryCumulantNorm 3 R (physicalThirdDefectAtHeat (Ω := Ω × (Fin 0 → UnitTorusCandidate))
        μ (r₀ := r₀) hm ht U.operator 0) ≤
        (C*(1-Real.log g)^28*g^4+D*‖b‖^2)*Real.exp (-2*T) := by
  let e := taggedThirdCompleteEndpointOrder4.symm
  obtain ⟨C,hC,hQ⟩ := φ.exists_initialHigherAtOutput_scaled_le (P := P)
    hm hδ hδsmall hα hc hB hA (by decide : 3 ≤ 3) e
  obtain ⟨D,hD,hDefect⟩ := exists_physicalThirdDefect_initialEnvelope_le hα
  refine ⟨C,D,hC,hD,?_⟩
  intro W ε strength counterterm hε hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₀₁ hπ hTime T hT
    r₀ R q L init μ U ht b g
  have hr₀ : 0 < r₀ := mul_pos hc hε
  have hR : 0 < R := mul_pos (Real.exp_pos _) hr₀
  have hrR : r₀ ≤ R := le_mul_of_one_le_left hr₀.le (Real.one_le_exp_iff.mpr hT)
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr₀ (3*δ) (init.operator ω) := by
    rw [show init.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB.le strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB.le hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  let V := ordinaryEffectivePath hm r₀ U.operator 0
  let K := cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)
  have hV : V = effectivePotential K ∘ U.operator :=
    ordinaryEffectivePath_eq_atRadius hm hr₀ hr₀ U.operator 0 (by rw [Real.exp_zero,one_mul])
  let c₀ := 3*δ/r₀^2
  have hc₀ : 0 < c₀ := div_pos (by positivity) (sq_pos_of_pos hr₀)
  let M := U.bound+U.bound^2*c₀⁻¹
  have hM : 0 ≤ M := add_nonneg U.bound_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hc₀.le))
  have hVb (ω : Ω × (Fin 0 → UnitTorusCandidate)) : ‖V ω‖ ≤ M := by
    rw [hV]
    have hGap : physicalScreeningGapAt m hm hr₀ (3*δ) (U.operator ω) := by
      rw [physicalScreeningOnProduct_empty_operator hm init q ω]
      exact hGap₀ ω.1
    have hh := (effective_fields_norm_le hm (pow_pos hr₀ 2) hc₀ _ (U.operator_inner_symmetric ω) hGap).1
    exact hh.trans (add_le_add (U.operator_norm_le ω) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (U.operator_norm_le ω) _) (inv_nonneg.mpr hc₀.le)))
  have hVm (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) := by
    rw [hV]
    exact measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r₀^2) hm (pow_pos hr₀ 2) f
  have hSta (x : UnitTorus) (y : Fin 3 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht (fun _ : Fin 3 ↦ V) ((x+·) ∘ y) =
        physicalHeatCumulant μ ht (fun _ : Fin 3 ↦ V) y := by
    rw [hV]
    exact physicalEffectiveCumulant_translate ht φ W m (r₀^2) hm (pow_pos hr₀ 2) hB.le hε
      strength counterterm L q (fun _ : Fin 3 ↦ false) y x
  let X := C*(1-Real.log g)^28*g^4
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  have hLog : 0 ≤ 1-Real.log g := by linarith only [Real.log_nonpos hg.le hg₁]
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hh := hQ W hε hR hε₁ hStrength hClear hg₁ hSize hTerm hSmall hr₀₁ hπ hTime hrR
  have hHt : α*cutoffTime r₀ T = α*R^2 := congrArg (α*·) (cutoffTime_eq_clockRadius_sq r₀ T)
  have hEq : physicalArityProfile μ ht V R 8 3 = aritySpatialScale R 3*endpointAnchoredNorm R 8
      (physicalOrdinaryScheduleCumulant (r₀ := r₀) P hm (mul_pos hα (sq_pos_of_pos hR)) init L q 3 0) := by
    unfold physicalArityProfile physicalOrdinaryScheduleCumulant
    rw [physicalHeatCumulant_eq_of_time_eq μ ht (mul_pos hα (sq_pos_of_pos hR)) hHt]
  have hRatio : (R/r₀)^(4-2*(3:ℤ)) = Real.exp (-2*T) := by
    change (Real.exp T*r₀/r₀)^(4-2*(3:ℤ)) = _
    rw [mul_div_cancel_right₀ _ hr₀.ne',show (4-2*(3:ℤ)) = -(2:ℤ) by decide,zpow_neg]
    change ((Real.exp T)^(2:ℕ))⁻¹ = _
    have hSq : (Real.exp T)^(2:ℕ) = Real.exp (T+T) := by rw [Real.exp_add,pow_two]
    rw [hSq,← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hStart : physicalArityProfile μ ht V R 8 3 ≤ ENNReal.ofReal (X*Real.exp (-2*T)) := by
    rw [hEq]
    refine hh.trans_eq ?_
    change ENNReal.ofReal (C*(R/r₀)^(4-2*(3:ℤ))*(1-Real.log g)^28*g^4) = _
    rw [hRatio]
    dsimp only [X]
    congr 1
    ring
  exact hDefect μ hr₀ hT hM V hVm hVb hSta X hX hStart

end FixedMass
