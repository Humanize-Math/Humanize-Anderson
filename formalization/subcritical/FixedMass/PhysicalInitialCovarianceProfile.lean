import FixedMass.PhysicalInitialRoughTail
import FixedMass.PhysicalOrdinaryMarkedCrude
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.PhysicalCoarseCovarianceMass

/-! Initial control of the physical covariance after subtracting its own
diagonal heat profile. The initial screening list is empty. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem UnitTorusMollifier.eventually_initialCovarianceProfile_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4)
    (hα : 0 < α) (hc : 0 < c) (hB : 0 ≤ B) (hSize : B * c^2 ≤ 1/8)
    (hstrength : 0 < strength) (hS : 0 ≤ S) (counterterm : ℝ → ℝ)
    (hTerm : ∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ S * (coupling strength ε)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in cutoffFilter, ∀ hε : 0 < ε,
      let r := c*ε
      let L := logCutoff ε
      let q : Fin 0 → ScreeningRadius := Fin.elim0
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) q
      let K := cutoffGreen m (r^2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let V := fun p ↦ effectivePotential K (U.operator p)
      let F := physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V) coarseCovarianceOrder
      ordinaryCumulantNorm 2 r (removeCumulantDiagonal (α*r^2) F) ≤
        C*(1+Real.log L)^22*(strength * L ^ (-1 / 2 : ℝ))^2 := by
  obtain ⟨b,hb,hTail⟩ := φ.eventually_initialRoughKernel_tail W hm hδ hδsmall hα hc hB hSize
    hstrength hS (k := 1) le_rfl counterterm hTerm
  obtain ⟨D,L₀,hD,hL₀,hCrude⟩ := exists_physicalOrdinaryCumulantNorm_polylog_of_rough
    (P := P) (k := 2) (k₀ := 1) hm (show 0 < 3*δ by positivity) hα
    (div_nonneg φ.radius_nonneg hc.le) hb hstrength le_rfl (by decide) coarseCovarianceOrder
  obtain ⟨A,hA,hProj⟩ := scaledCumulantNorm_removeDiagonal_le (L := 1) (n := 3) hα
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  have hε₀ : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hr₀ : Tendsto (fun ε : ℝ ↦ c*ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using hε₀.const_mul c
  have hπ₀ : Tendsto (fun ε : ℝ ↦ 2*Real.pi*(c*ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using hr₀.const_mul (2*Real.pi)
  have ht₀ : Tendsto (fun ε : ℝ ↦ 4*(α*(c*ε)^2)) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (((hr₀.pow 2).const_mul α).const_mul 4)
  have hSmall : ∀ᶠ ε in cutoffFilter, S * coupling strength ε ^ 2 ≤ 1 / 8 := by
    have h := ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul S
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using
      h.eventually_le_const (show S * (0 : ℝ)^2 < 1 / 8 by norm_num)
  filter_upwards [hTerm,hSmall,hTail,tendsto_logCutoff_atTop.eventually_ge_atTop L₀,
    hr₀.eventually_le_const zero_lt_one,hπ₀.eventually_le_const zero_lt_one,ht₀.eventually_le_const zero_lt_one]
    with ε hTermε hSmallε hTailε hLog hr₁ hπ ht₁
  intro hε r L q μ U K ht V F
  have hr : 0 < r := mul_pos hc hε
  let U₀ := clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
  let V₀ (ω : Ω) := effectivePotential K (U₀.operator ω)
  have hV₀ (f : UnitTorusL2) : Measurable (fun ω ↦ V₀ ω f) :=
    measurable_effectivePotential_total_apply U₀.operator U₀.bound_nonneg U₀.operator_norm_le U₀.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hU (ω : Ω × (Fin 0 → UnitTorusCandidate)) : U.operator ω = U₀.operator ω.1 :=
    physicalScreeningOnProduct_empty_operator hm U₀ q ω
  have hGap₀ (ω : Ω) : physicalScreeningGapAt m hm hr (3*δ) (U₀.operator ω) := by
    rw [show U₀.operator ω = initialEffectivePotential B strength ε (counterterm ε) (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize (hTermε.trans hSmallε)
      (φ.sample W ε ω)
  have hGap (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
    rw [hU]
    exact hGap₀ ω.1
  have hReach : screeningScheduleInputReach q + ε*φ.radius ≤ (φ.radius/c)*r := by
    rw [show screeningScheduleInputReach q = 0 by simp [screeningScheduleInputReach],zero_add]
    exact le_of_eq (by dsimp only [r]; field_simp [hc.ne']; ring)
  let z := roughThreshold strength L 1
  have hT (x : UnitTorus) : μ (physicalRoughKernelGood ht r z V x)ᶜ ≤
      ENNReal.ofReal (Real.exp (-(b*L*z^2))) := by
    have hEq : V = V₀ ∘ Prod.fst := funext fun ω ↦ congrArg (effectivePotential K) (hU ω)
    have hPre : (physicalRoughKernelGood ht r z V x)ᶜ =
        Prod.fst ⁻¹' (physicalRoughKernelGood ht r z V₀ x)ᶜ := by
      rw [hEq]
      rfl
    rw [hPre, (measurePreserving_physicalScreeningProductLaw_fst P L q).measure_preimage
      ((measurableSet_physicalRoughKernelGood ht hr V₀ hV₀ x).compl).nullMeasurableSet]
    exact (hTailε hε x z le_rfl).le
  have hC := hCrude φ W hB hε hr hLog hr₁ hπ ht₁ (counterterm ε) q hReach (.of_forall hGap) hT
  have hInt : Integrable F := by
    let M := U.bound*r^2
    have hM : 0 ≤ M := mul_nonneg U.bound_nonneg (sq_nonneg _)
    have hSize : U.bound ≤ M/r^2 := by
      change U.bound ≤ U.bound*r^2/r^2
      rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
    have hVb (ω : Ω × (Fin 0 → UnitTorusCandidate)) :
        ‖V ω‖ ≤ (M+M^2/(3*δ))/r^2 :=
      effectivePotential_norm_le_of_scaled_gap hm hr (by positivity) hM U ω hSize (hGap ω)
    obtain ⟨hFm,N,hFN⟩ := physicalRelativeCumulant_measurable_bounded μ ht
      (show 0 ≤ (M+M^2/(3*δ))/r^2 by positivity)
      (fun _ : Fin 2 ↦ V) coarseCovarianceOrder (fun _ ↦ hV) (fun _ ↦ hVb)
    exact (integrable_const N).mono' hFm.aestronglyMeasurable (.of_forall hFN)
  calc
    _ ≤ A * ordinaryCumulantNorm 2 r F := hProj hr _ F hInt
    _ ≤ A * (D*(1+Real.log L)^22*(strength * L ^ (-1/2 : ℝ))^2) :=
      mul_le_mul_of_nonneg_left hC hA
    _ = _ := by ring

end FixedMass

