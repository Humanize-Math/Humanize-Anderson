import FixedMass.PhysicalNonlinearFrozenPath
import FixedMass.PhysicalNonlinearCellMoments
import FixedMass.NonlinearTimeIntegratedMoments

/-! The flow-cell moment bound holds after integrating the actual
logarithmic flow over an interval with fixed screening. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem cutoffTime_eq_logRadius_sq (r₀ s : ℝ) :
    cutoffTime r₀ s = (r₀*Real.exp s)^2 := by
  rw [cutoffTime,mul_pow,← Real.exp_nat_mul]
  norm_num

theorem ordinaryEffectivePath_eq_at_logRadius {Ω : Type*} [MeasurableSpace Ω]
    {m r₀ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (U : Ω → UnitTorusOperator) (s : ℝ) :
    let ρ := r₀*Real.exp s
    let hρ := mul_pos hr₀ (Real.exp_pos s)
    ordinaryEffectivePath hm r₀ U s = fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U ω) := by
  intro ρ hρ
  funext ω
  unfold ordinaryEffectivePath cutoffGreenLog
  rw [cutoffTime_eq_logRadius_sq]
  rw [cutoffGreenPath_of_pos hm (sq_pos_of_pos hρ)]

set_option maxHeartbeats 2600000 in
theorem exists_integral_abs_physicalFrozenNonlinearInterval_pow_le
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα' : 2*α < 1)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L r₀ r ρmax z₀ a b : ℝ},
      0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr₀ : 0 < r₀), 0 < r → 0 < ρmax → a ≤ b →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ s ∈ Ioc a b, let ρ := r₀*Real.exp s; ρ ≤ ρmax ∧
        ρ ≤ 1/2 ∧ 2*Real.pi*ρ ≤ 1 ∧ 4*(α*ρ^2) ≤ 1) →
      (∀ s ∈ Ioc a b, ∀ᵐ ω ∂P,
        physicalScreeningGapAt m hm (mul_pos hr₀ (Real.exp_pos s)) δ (U.operator ω)) →
      (∀ s ∈ Ioc a b, ∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        P (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (mul_pos hr₀ (Real.exp_pos s))))
          (r₀*Real.exp s) z (ordinaryEffectivePath hm r₀ U.operator s) x)ᶜ ≤
          ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (ψ : ℝ → C(UnitTorus × UnitTorus, ℝ)), Measurable (fun p : ℝ × (UnitTorus × UnitTorus) ↦ ψ p.1 p.2) →
      ∀ (S : Set UnitTorus), MeasurableSet S →
      (∀ s ∈ Ioc a b, (volume : Measure UnitTorus).real S ≤ (r₀*Real.exp s)^4) →
      ∀ {H w : ℝ}, 0 ≤ H → 0 < w →
      (∀ s ∈ Ioc a b, ∀ x ∈ S, ∀ y, ‖ψ s (x,y)‖ ≤ (H/r^2)*w) →
      ∀ p : ℕ, 0 < p →
      let Z (ω : Ω) := ∫ s in a..b, physicalFrozenNonlinearPairing hm hr₀ hα U.operator
        (fun p ↦ ψ p.1 p.2) S s ω / ((ρmax/r)^2*w)
      Integrable (fun q : Ω × ℝ ↦ physicalFrozenNonlinearPairing hm hr₀ hα U.operator
        (fun p ↦ ψ p.1 p.2) S q.2 q.1 / ((ρmax/r)^2*w)) (P.prod ((volume : Measure ℝ).restrict (Ioc a b))) ∧
      Integrable (fun ω ↦ |Z ω|^p) P ∧
        (∫ ω, |Z ω|^p ∂P) ≤ ((b-a)*B*H*(2*z₀^2+4*C^2*(p : ℝ)/L))^p := by
  obtain ⟨B,C,hB,hC,hMom⟩ := exists_integral_screened_physicalNonlinearFlowCellPairing_pow_le
    hm hδ hα hα' hc hA hz₁
  refine ⟨B,C,hB,hC,?_⟩
  intro Ω _ P _ L r₀ r ρmax z₀ a b hL hz₀ hzUpper hr₀ hr hρmax hab U hGeom hGap hTail ψ hψm S
    hS hSVolume H w hH hw hψ p hp Z
  let ψt (p : ℝ × (UnitTorus × UnitTorus)) := ψ p.1 p.2
  let denom := (ρmax/r)^2*w
  have hDen : 0 < denom := by dsimp only [denom]; positivity
  let F (ω : Ω) (s : ℝ) := (Ioc a b).indicator
    (fun s ↦ physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψt S s ω/denom) s
  let M := B*H*(2*z₀^2+4*C^2*(p : ℝ)/L)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hJoint := measurable_physicalFrozenNonlinearPairing hm hr₀ hα U.bound_nonneg U.operator U.operator_norm_le
    U.operator_measurable ψt hψm S
  have hFm : Measurable (uncurry F) := by
    let G (q : Ω × ℝ) := physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψt S q.2 q.1 / denom
    have hG : Measurable G := (hJoint.comp (measurable_swap (α := Ω) (β := ℝ))).div_const _
    change Measurable ((Prod.snd ⁻¹' Ioc a b).indicator G)
    exact hG.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hF (s : ℝ) : Integrable (fun ω ↦ |F ω s|^p) P ∧ (∫ ω, |F ω s|^p ∂P) ≤ M^p := by
    by_cases hs : s ∈ Ioc a b
    · let ρ := r₀*Real.exp s
      have hρ : 0 < ρ := mul_pos hr₀ (Real.exp_pos s)
      letI : Fact (0 < (1 : ℝ)/ρ) := ⟨one_div_pos.mpr hρ⟩
      obtain ⟨hρup,hρhalf,hπ,hTime⟩ := hGeom s hs
      let ht := mul_pos hα (sq_pos_of_pos hρ)
      let V := fun ω ↦ effectivePotential (cutoffGreen m (ρ^2) hm (pow_pos hρ 2)) (U.operator ω)
      have hV : ordinaryEffectivePath hm r₀ U.operator s = V := ordinaryEffectivePath_eq_at_logRadius hm hr₀ U.operator s
      have hT (x : UnitTorus) (z : ℝ) (hz : z ∈ Icc z₀ z₁) :
          P (physicalRoughKernelGood ht ρ z V x)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(c*L*z^2))) := by
        have h := hTail s hs x z hz
        rw [hV] at h
        exact h
      let F₀ (ω : Ω) := physicalNonlinearFlowCellPairing ht m ρ α V (ψ s) S ω/((ρ/r)^2*w)
      have hMom₀ : Integrable (fun ω ↦ |F₀ ω|^p) P ∧ (∫ ω, |F₀ ω|^p ∂P) ≤ M^p :=
        hMom P hL hz₀ hzUpper hρ hr hρhalf hπ hTime U (hGap s hs) hT (ψ s) S hS (hSVolume s hs)
          hH hw (hψ s hs) p
      let d := ((ρ/r)^2*w)/denom
      have hd : 0 ≤ d := by dsimp only [d]; positivity
      have hd₁ : d ≤ 1 :=
        (div_le_one hDen).2 (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg hρ.le hr.le) (div_le_div_of_nonneg_right hρup hr.le) _) hw.le)
      have hEq (ω : Ω) : F ω s = d*F₀ ω := by
        simp only [F,indicator_of_mem hs,physicalFrozenNonlinearPairing,hV]
        change physicalNonlinearFlowCellPairing ht m ρ α V (ψ s) S ω/denom = d*F₀ ω
        dsimp only [d,F₀]
        field_simp [hr.ne',hρ.ne',hw.ne',hDen.ne'] <;> ring
      simp_rw [hEq,abs_mul,abs_of_nonneg hd,mul_pow]
      refine ⟨hMom₀.1.const_mul _,?_⟩
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hMom₀.2 (pow_nonneg hd _)).trans ?_
      exact mul_le_of_le_one_left (pow_nonneg hM _) (pow_le_one₀ hd hd₁)
    · simp only [F,indicator_of_not_mem hs,abs_zero,zero_pow hp.ne',integrable_zero,integral_zero,true_and]
      positivity
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  haveI : IsFiniteMeasure ν := ⟨by
    change (volume : Measure ℝ).restrict (Ioc a b) univ < ⊤
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hJointPow := integrable_prod_abs_pow_of_uniform_moments P ν F hFm hM hF
  let Raw (q : Ω × ℝ) := physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψt S q.2 q.1/denom
  have hRawm : Measurable Raw := (hJoint.comp (measurable_swap (α := Ω) (β := ℝ))).div_const _
  have hRaw : Integrable Raw (P.prod ν) := by
    refine ((integrable_const (1:ℝ)).add hJointPow).mono' hRawm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)]
      with q hq
    change ‖Raw q‖ ≤ 1+|F q.1 q.2|^p
    rw [show F q.1 q.2 = Raw q from indicator_of_mem hq _,Real.norm_eq_abs]
    by_cases h : 1 ≤ |Raw q|
    · exact (by simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ p from hp) :
        |Raw q| ≤ |Raw q|^p).trans (le_add_of_nonneg_left zero_le_one)
    · exact (le_of_not_ge h).trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _))
  obtain ⟨hI,hLe⟩ := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments P ν F hFm hM hp hF
  have hZ (ω : Ω) : (∫ s, F ω s ∂ν) = Z ω := by
    change (∫ s in Ioc a b, F ω s) = _
    rw [show Z ω = ∫ s in a..b, physicalFrozenNonlinearPairing hm hr₀ hα U.operator ψt S s ω/denom from rfl,
      intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦ indicator_of_mem hs _)
  simp_rw [hZ] at hI hLe
  refine ⟨hRaw,hI,hLe.trans_eq ?_⟩
  have hν : ν.real univ = b-a := by
    simp only [ν,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [hν]
  dsimp only [M]
  ring

end FixedMass
