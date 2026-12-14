import FixedMass.InitialMean
import FixedMass.PhysicalMarkedClockSymmetric
import FixedMass.PhysicalMarkedClockValidLaw
import FixedMass.PhysicalScreeningEmptySchedule
import FixedMass.PhysicalNonlinearFrozenMoments

/-! The marked zero mode at the initial physical clock is the
literal microscopic mean appearing in the initial response bound. -/

open Function MeasureTheory PAM4D Set Complex
open scoped FixedMass Classical InnerProductSpace ComplexConjugate

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem physicalMarkedClockMass_empty_eq_microscopic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength ε c C L : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B*c^2 ≤ 1/8) (hC : |C| * (c*ε)^2 ≤ 1/8)
    (q : Fin 0 → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    physicalMarkedClockMass μ (r₀ := c*ε) hm (physicalScreeningValidOnProduct hm U₀ q).operator 0 =
      (microscopicInitialMarkedMean φ W m B strength ε c C hm hε hc:ℂ) := by
  intro μ U₀
  let r := c*ε
  let hr := mul_pos hc hε
  let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
  let e := torusOperatorMode 1 (0:Grid 4)
  let F (ω : Ω) := kernelPair (effectiveMarked K (U₀.operator ω)) e e
  have hU (ω : Ω) : U₀.operator ω = initialEffectivePotential B strength ε C (φ.sample W ε ω) :=
    clampedScreeningInitial_operator_eq hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε) ω
  have hτ : cutoffTime r 0 = r^2 := by rw [cutoffTime_eq_logRadius_sq,Real.exp_zero,mul_one]
  have hK : cutoffGreenLog m hm r 0 = K := by
    rw [cutoffGreenLog,cutoffGreenPath_of_pos hm (cutoffTime_pos hr 0)]
    have hTime {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (he : t=u) : cutoffGreen m t hm ht = cutoffGreen m u hm hu := by
      subst u
      rfl
    exact hTime (cutoffTime_pos hr 0) (pow_pos hr 2) hτ
  have hMp : MeasurePreserving (Prod.fst : Ω × (Fin 0 → UnitTorusCandidate) → Ω) μ P :=
    measurePreserving_physicalScreeningProductLaw_fst P L q
  have hFM : Measurable F :=
    measurable_kernelPair (fun f => (U₀.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst) e e
  have hF (ω : Ω) : F ω = (F ω).re := by
    have hPos : 0 < (3/4:ℝ)*(r^2)⁻¹ := by positivity
    have hI : IsUnit (1-U₀.operator ω*K) := by
      apply screenedFactor_isUnit_of_positive_gap hm (pow_pos hr 2) hPos _ (U₀.operator_inner_symmetric ω)
      rw [hU]
      exact microscopic_initial_gap hm hB hε hc hLocal hC strength (φ.sample W ε ω)
    have h := conj_kernelPair_swap_of_inner_symmetric (effectiveMarked K (U₀.operator ω))
      (effectiveMarked_inner_symmetric_of_screened hm (pow_pos hr 2) hI (U₀.operator_inner_symmetric ω)) e e
    change conj (F ω) = F ω at h
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · rw [Complex.ofReal_im]
      linarith only [hi]
  rw [physicalMarkedClockMass_valid_eq_raw hm L U₀ q,physicalMarkedClockMass,hK]
  simp_rw [physicalScreeningOnProduct_empty_operator hm U₀ q]
  change (∫ p,F p.1 ∂μ) = _
  have hMap : (∫ p,F p.1 ∂μ) = ∫ p,F p ∂P := by
    have hM : AEStronglyMeasurable F (μ.map (Prod.fst : Ω × (Fin 0 → UnitTorusCandidate) → Ω)) := by
      rw [hMp.map_eq]
      exact hFM.aestronglyMeasurable
    have h := integral_map hMp.measurable.aemeasurable hM
    rw [hMp.map_eq] at h
    exact h.symm
  rw [hMap]
  let f (ω : Ω) : ℝ := (F ω).re
  have hEq : (∫ ω,f ω ∂P) = microscopicInitialMarkedMean φ W m B strength ε c C hm hε hc := by
    unfold microscopicInitialMarkedMean
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ω
    simp only [f,F,hU,kernelPair]
    rfl
  calc
    _ = ∫ ω,(f ω:ℂ) ∂P := integral_congr_ae (.of_forall hF)
    _ = Complex.ofReal (∫ ω,f ω ∂P) := integral_complex_ofReal
    _ = _ := congrArg Complex.ofReal hEq

theorem norm_physicalMarkedClockMass_empty_sub_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m B strength ε c C L : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hε : 0 < ε) (hc : 0 < c) (hLocal : B*c^2 ≤ 1/8) (hC : |C| * (c*ε)^2 ≤ 1/8)
    (D : ℝ) (hTest : ∀ x : UnitTorus, ‖initialNoiseTest φ hε x‖ ≤ D/ε^2)
    (q : Fin 0 → ScreeningRadius) :
    let μ := physicalScreeningProductLaw P L q
    let U₀ := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let τ := (c*ε)^2
    ‖physicalMarkedClockMass μ (r₀ := c*ε) hm (physicalScreeningValidOnProduct hm U₀ q).operator 0-1‖ ≤
      2 * |τ*C| + 5*(c^4*D^2*(coupling strength ε)^2+(τ*C)^2) := by
  intro μ U₀ τ
  rw [physicalMarkedClockMass_empty_eq_microscopic φ W hm hB hε hc hLocal hC q]
  have h := microscopicInitialMarkedMean_error (strength := strength) φ W hm hB hε hc hLocal hC D hTest
  simpa only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h

end FixedMass
