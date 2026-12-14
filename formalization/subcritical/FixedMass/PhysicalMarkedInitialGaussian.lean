import FixedMass.PhysicalMarkedInitialMoments

/-! At the unscreened microscopic start the marked fluctuation has
Gaussian moments, using the clamp in the large-envelope regime. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalMarkedInitialGaussianFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2700000 in
theorem UnitTorusMollifier.exists_initialPhysicalMarkedKernel_gaussian_tail (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hα : 0 < α) (hc : 0 < c) :
    ∃ D C γ : ℝ, 0 < D ∧ 1 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 ≤ strength → ε < 1 → ε * (2 * (φ.radius + 3)) < 1 →
      B * c ^ 2 ≤ 1 / 8 → |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 →
      c * ε ≤ 1 → 2 * Real.pi * (c * ε) ≤ 1 → 2 * (α * (c * ε) ^ 2) ≤ 1 →
      ∀ (x y : UnitTorus) (u : ℝ), 1 ≤ u →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let Q (ω : Ω) := physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)-1) (x,y)
      P {ω | D*(coupling strength ε+r^2*|counterterm|)*u*Real.exp (-(γ*(dist x y/r))) <
        r^4*‖Q ω‖} ≤ ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  obtain ⟨D₀,C,γ₀,hD₀,hC,hγ₀,hTail⟩ := φ.exists_initialPhysicalMarkedKernel_two_terms_tail hm hδ hδsmall hα hc
  obtain ⟨A,γ₁,hA,hγ₁,hKernel⟩ := exists_smoothedMarked_sub_identity_le_of_two_local_bounds hm
    (show 0 < 3*δ by positivity) hα
  let D := 2*D₀+A
  let γ := min γ₀ γ₁
  have hD : 0 < D := by dsimp only [D]; positivity
  have hγ : 0 < γ := lt_min hγ₀ hγ₁
  refine ⟨D,C,γ,hD,hC,hγ,?_⟩
  intro Ω _ P W B ε strength counterterm hB hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime
    x y u hu r U K ht Q
  have hr : 0 < r := mul_pos hc hε
  let a := (coupling strength ε+r^2*|counterterm|)*u
  have ha : 0 ≤ a := by
    dsimp only [a]
    have hg : 0 ≤ coupling strength ε := div_nonneg hStrength (Real.sqrt_nonneg _)
    positivity
  have hD₁ : 2*D₀ ≤ D := le_add_of_nonneg_right hA
  have hDA : A ≤ D := le_add_of_nonneg_left (mul_nonneg (by norm_num) hD₀.le)
  have hExp {b : ℝ} (hb : γ ≤ b) :
      Real.exp (-(b*(dist x y/r))) ≤ Real.exp (-(γ*(dist x y/r))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb (div_nonneg dist_nonneg hr.le)))
  by_cases h : a ≤ 1
  · have hSq : a^2 ≤ a := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]
    have hScale : D₀*(a+a^2) ≤ D*a := by
      refine (mul_le_mul_of_nonneg_left (add_le_add_left hSq _) hD₀.le).trans ?_
      exact (show D₀*(a+a) = (2*D₀)*a by ring).le.trans (mul_le_mul_of_nonneg_right hD₁ ha)
    have hThresh : D₀*(a+a^2)*Real.exp (-(γ₀*(dist x y/r))) ≤ D*a*Real.exp (-(γ*(dist x y/r))) :=
      mul_le_mul hScale (hExp (min_le_left _ _)) (Real.exp_nonneg _) (mul_nonneg hD.le ha)
    refine (measure_mono ?_).trans (hTail W hB hε hStrength hClear hSize hTerm hr₁ hπ hTime x y u hu)
    intro ω hω
    change D*(coupling strength ε+r^2*|counterterm|)*u*Real.exp (-(γ*(dist x y/r))) < r^4*‖Q ω‖ at hω
    change D₀*(a+a^2)*Real.exp (-(γ₀*(dist x y/r))) < r^4*‖Q ω‖
    exact (hThresh.trans_eq (by dsimp only [a]; ring)).trans_lt hω
  · have h₁ : 1 ≤ a := (lt_of_not_ge h).le
    have hSizeU : r^2*U.bound ≤ 1/4 := by
      change (c*ε)^2*(B/ε^2+|counterterm|) ≤ 1/4
      have hEq : (c*ε)^2*(B/ε^2+|counterterm|) = B*c^2+|counterterm| * (c*ε)^2 := by
        field_simp [hε.ne']
        <;> ring
      rw [hEq]
      linarith only [hSize,hTerm]
    have hLocal (w : UnitTorus) (ω : Ω) (z : UnitTorus) :
        |U.value (ω,z)| ≤ U.bound*Real.exp (γ₁*(dist z w/r)) :=
      (U.abs_le_bound _).trans (le_mul_of_one_le_right U.bound_nonneg (Real.one_le_exp (by positivity)))
    have hPoint (ω : Ω) : r^4*‖Q ω‖ ≤ D*a*Real.exp (-(γ*(dist x y/r))) := by
      have hGap : physicalScreeningGapAt m hm hr (3*δ) (U.operator ω) := by
        rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
          clampedScreeningInitial_operator_eq hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
        exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε ω)
      have hSmall : (r^2*U.bound+r^2*U.bound)+(r^2*U.bound)*(r^2*U.bound) ≤ 1 := by
        have h₀ : 0 ≤ r^2*U.bound := mul_nonneg (sq_nonneg _) U.bound_nonneg
        have hSq := pow_le_pow_left₀ h₀ hSizeU 2
        nlinarith only [hSizeU,hSq]
      have hScale : A*((r^2*U.bound+r^2*U.bound)+(r^2*U.bound)*(r^2*U.bound)) ≤ D*a :=
        ((mul_le_mul_of_nonneg_left hSmall hA).trans_eq (mul_one _)).trans (hDA.trans (le_mul_of_one_le_right hD.le h₁))
      have h := hKernel hr hr₁ hπ hTime U ω hGap x y U.bound_nonneg U.bound_nonneg (hLocal x ω) (hLocal y ω)
      exact (by simpa only [neg_mul] using h : r^4*‖Q ω‖ ≤ _).trans
        (mul_le_mul hScale (hExp (min_le_right _ _)) (Real.exp_nonneg _) (mul_nonneg hD.le ha))
    have hEmpty : {ω | D*(coupling strength ε+r^2*|counterterm|)*u*Real.exp (-(γ*(dist x y/r))) <
        r^4*‖Q ω‖} = ∅ := by
      ext ω
      constructor
      · intro hω
        have h := (hPoint ω).trans_eq (show D*a*Real.exp (-(γ*(dist x y/r))) =
          D*(coupling strength ε+r^2*|counterterm|)*u*Real.exp (-(γ*(dist x y/r))) by dsimp only [a]; ring)
        exact False.elim ((not_lt.mpr h) hω)
      · exact False.elim
    rw [hEmpty,measure_empty]
    exact zero_le _

set_option maxHeartbeats 2100000 in
theorem UnitTorusMollifier.exists_initialPhysicalMarkedKernel_gaussian_eLpNorm (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hα : 0 < α) (hc : 0 < c) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε * (2 * (φ.radius + 3)) < 1 →
      B * c ^ 2 ≤ 1 / 8 → |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 →
      c * ε ≤ 1 → 2 * Real.pi * (c * ε) ≤ 1 → 2 * (α * (c * ε) ^ 2) ≤ 1 →
      ∀ (x y : UnitTorus) (p : ℕ), 0 < p →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let Q (ω : Ω) := physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)-1) (x,y)
      eLpNorm Q p P ≤ ENNReal.ofReal (C * r⁻¹^4 * (coupling strength ε + r ^ 2 * |counterterm|) *
        Real.sqrt p * Real.exp (-(γ * (dist x y / r)))) := by
  obtain ⟨D,A,γ,hD,hA,hγ,hTail⟩ := φ.exists_initialPhysicalMarkedKernel_gaussian_tail hm hδ hδsmall hα hc
  let C := (1+A*Real.exp 1)*D
  have hC : 0 < C := by
    have hA₀ := zero_lt_one.trans_le hA
    dsimp only [C]
    positivity
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ P _ W B ε strength counterterm hB hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hTime x y p hp r U K ht Q
  have hr : 0 < r := mul_pos hc hε
  let β := coupling strength ε+r^2*|counterterm|
  have hβ : 0 < β := add_pos_of_pos_of_nonneg
    (div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))) (by positivity)
  let M := D*r⁻¹^4*β*Real.exp (-(γ*(dist x y/r)))
  have hM : 0 < M := by dsimp only [M]; positivity
  let J (ω : Ω) := effectiveMarked K (U.operator ω)-1
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) := by
    change Measurable (fun ω => effectiveMarked K (U.operator ω) f-f)
    exact ((U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst).sub_const _
  have hQm : Measurable Q := by
    change Measurable (fun ω => innerSL ℂ (physicalHeatVector ht x) (J ω (physicalHeatVector ht y)))
    exact (innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hJ (physicalHeatVector ht y))
  have hProb (u : ℝ) (hu : 1 ≤ u) : P {ω | M*u < ‖Q ω‖} ≤ ENNReal.ofReal (A*Real.exp (-(u^2))) := by
    refine (measure_mono ?_).trans (hTail W hB hε hStrength.le hε₁ hClear hSize hTerm hr₁ hπ hTime x y u hu)
    intro ω hω
    change M*u < ‖Q ω‖ at hω
    change D*β*u*Real.exp (-(γ*(dist x y/r))) < r^4*‖Q ω‖
    have hEq : r^4*(M*u) = D*β*u*Real.exp (-(γ*(dist x y/r))) := by
      dsimp only [M]
      rw [inv_pow]
      field_simp [hr.ne']
      <;> ring
    rw [← hEq]
    exact mul_lt_mul_of_pos_left hω (pow_pos hr 4)
  have h := eLpNorm_le_of_gaussian_envelope_tail P hQm.norm (fun ω => norm_nonneg (Q ω)) hM hA hProb hp
  rw [eLpNorm_norm] at h
  exact h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [C,M,β]; ring))

end FixedMass
