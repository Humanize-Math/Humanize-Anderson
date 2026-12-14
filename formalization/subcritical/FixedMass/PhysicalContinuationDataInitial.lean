import FixedMass.PhysicalContinuationData
import FixedMass.PhysicalInitialRoughTail
import FixedMass.PhysicalScreeningEmptySchedule

/-! The initial rough tail on the shooting sample space is the literal
microscopic Gaussian-start bound transported through the empty product. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1300000 in
theorem physicalOrdinaryRoughTail_empty_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (L m : ℝ) (hm : 0 < m) {r₀ : ℝ} (hr₀ : 0 < r₀) {α : ℝ} (hα : 0 < α)
    (U : ScreeningPotentialSection Ω) (q : Fin 0 → ScreeningRadius) (z : ℝ) :
    let K := cutoffGreen m (r₀^2) hm (pow_pos hr₀ 2)
    let t := mul_pos hα (sq_pos_of_pos hr₀)
    let V (ω : Ω) := effectivePotential K (U.operator ω)
    physicalOrdinaryRoughTail P L m hm hr₀ hα U q 0 z =
      P.real (physicalRoughKernelGood t r₀ z V 0)ᶜ := by
  intro K t V
  have h := physicalOrdinaryRoughTail_eq_at_cutoff P L m hm hr₀ hα U q 0 z
  have hr' : r₀*Real.exp 0 = r₀ := by simp
  have hCut := physicalRoughKernelGood_effective_eq_of_radius_eq hm hα
    (mul_pos hr₀ (Real.exp_pos 0)) hr₀ hr' (physicalScreeningOnProduct m hm U q) z
  let F (ω : Ω × (Fin 0 → UnitTorusCandidate)) :=
    effectivePotential K ((physicalScreeningOnProduct m hm U q).operator ω)
  let A := physicalRoughKernelGood t r₀ z V 0
  have hF : F = V ∘ Prod.fst := by
    funext p
    exact congrArg (effectivePotential K) (physicalScreeningOnProduct_empty_operator hm U q p)
  have hA : MeasurableSet A := measurableSet_physicalRoughKernelGood t hr₀ V
    (measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r₀^2) hm (pow_pos hr₀ 2)) 0
  have hEq : (physicalRoughKernelGood t r₀ z F 0)ᶜ =
      Prod.fst ⁻¹' Aᶜ := by
    ext p
    change (¬ p ∈ physicalRoughKernelGood t r₀ z F 0) ↔ _
    rw [hF]
    rfl
  have hRes : (physicalScreeningProductLaw P L q).real
      ((physicalRoughKernelGood t r₀ z F 0)ᶜ) = P.real Aᶜ := by
    rw [hEq,Measure.real_def,Measure.real_def,
      (measurePreserving_physicalScreeningProductLaw_fst P L q).measure_preimage hA.compl.nullMeasurableSet]
  exact h.trans ((congrArg (fun S ↦ (physicalScreeningProductLaw P L q).real Sᶜ) hCut).trans hRes)

set_option maxHeartbeats 1800000 in
theorem exists_eventually_physicalContinuationData_initial_uniform_counterterm
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hB : 0 ≤ B) (hSize : B*c^2 ≤ 1/8)
    (hstrength : 0 < strength) {k : ℕ} (hk : 1 ≤ k) :
    ∃ b > 0, ∀ {S : ℝ}, 0 ≤ S → ∀ᶠ ε in cutoffFilter,
      ∀ (hε : 0 < ε) (counterterm : ℝ), |counterterm| * (c*ε)^2 ≤ S*coupling strength ε^2 →
      ∀ {n : ℕ} (q : Fin n → ScreeningRadius)
      (s : ℕ → ℝ) (h₀ : s 0 = 0) (f : UnitTorusL2)
      (meanConstant zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℝ → Prop),
      let L := logCutoff ε
      let D := physicalContinuationData P L m hm (mul_pos hc hε) hα hB strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s f meanConstant b
        (roughThreshold strength L k) zMax weakLower weakRate rareRate momentBefore momentJump counterterm
      D.StrictRough (D.tailBefore 0 0) := by
  obtain ⟨b,hb,hInit⟩ := φ.eventually_initialRoughKernel_tail_uniform_counterterm W hm hδ hδsmall hα hc hB hSize
    hstrength hk
  refine ⟨b,hb,?_⟩
  intro S hS
  filter_upwards [hInit hS] with ε hεInit
  intro hε counterterm hTerm n q s h₀ f meanConstant zMax weakLower weakRate rareRate momentBefore momentJump L D z hz
  have h := hεInit hε counterterm hTerm (0:UnitTorus) z hz.1
  have hFinite : ENNReal.ofReal (Real.exp (-(b*L*z^2))) ≠ ∞ := ENNReal.ofReal_lt_top.ne
  have hReal := (ENNReal.toReal_lt_toReal (ne_top_of_lt (h.trans ENNReal.ofReal_lt_top)) hFinite).2 h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hReal
  simpa only [D,physicalContinuationData,dif_pos (Nat.zero_le n),mul_zero,add_zero,h₀,
    ContinuationData.roughBound,← neg_mul,physicalOrdinaryRoughTail_empty_zero,Measure.real_def] using hReal

set_option maxHeartbeats 1800000 in
theorem exists_eventually_physicalContinuationData_initial
    {P : Measure Ω} [IsProbabilityMeasure P] (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ α c B strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4)
    (hα : 0 < α) (hc : 0 < c) (hB : 0 ≤ B) (hSize : B*c^2 ≤ 1/8)
    (hstrength : 0 < strength) (hS : 0 ≤ S) {k : ℕ} (hk : 1 ≤ k) (counterterm : ℝ → ℝ)
    (hTerm : ∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ S*coupling strength ε^2) :
    ∃ b > 0, ∀ᶠ ε in cutoffFilter, ∀ (hε : 0 < ε) {n : ℕ} (q : Fin n → ScreeningRadius)
      (s : ℕ → ℝ) (h₀ : s 0 = 0) (f : UnitTorusL2)
      (meanConstant zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℝ → Prop),
      let L := logCutoff ε
      let D := physicalContinuationData P L m hm (mul_pos hc hε) hα hB strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s f meanConstant b
        (roughThreshold strength L k) zMax weakLower weakRate rareRate momentBefore momentJump (counterterm ε)
      D.StrictRough (D.tailBefore 0 0) := by
  obtain ⟨b,hb,hInit⟩ := exists_eventually_physicalContinuationData_initial_uniform_counterterm
    φ W hm hδ hδsmall hα hc hB hSize hstrength hk
  refine ⟨b,hb,?_⟩
  filter_upwards [hInit hS,hTerm] with ε h hbound
  intro hε
  exact h hε (counterterm ε) hbound

end FixedMass
