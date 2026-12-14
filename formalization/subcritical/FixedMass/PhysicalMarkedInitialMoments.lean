import FixedMass.PhysicalInitialRoughTail
import FixedMass.PhysicalMarkedInitialKernel
import FixedMass.GaussianEnvelopeMoments

/-! The microscopic marked fluctuation is controlled by the Gaussian
local envelope of the clamped initial multiplier. -/

open Filter MeasureTheory PAM4D Set
open scoped ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialPhysicalMarkedKernel_two_terms_tail (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hα : 0 < α) (hc : 0 < c) :
    ∃ D C γ : ℝ, 0 < D ∧ 1 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 ≤ strength → ε * (2 * (φ.radius + 3)) < 1 →
      B * c ^ 2 ≤ 1 / 8 → |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 →
      c * ε ≤ 1 → 2 * Real.pi * (c * ε) ≤ 1 → 2 * (α * (c * ε) ^ 2) ≤ 1 →
      ∀ (x y : UnitTorus) (u : ℝ), 1 ≤ u →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let Q (ω : Ω) := physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)-1) (x,y)
      let a := (coupling strength ε + r ^ 2 * |counterterm|)*u
      P {ω | D * (a+a^2) *
        Real.exp (-(γ * (dist x y / r))) < r ^ 4 * ‖Q ω‖} ≤ ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  obtain ⟨A,γ,hA,hγ,hQ⟩ := exists_smoothedMarked_sub_identity_le_of_two_local_bounds hm
    (show 0 < 3*δ by positivity) hα
  obtain ⟨C,hC,hTail⟩ := exists_microscopicNoise_exponentialEnvelope_tail hγ hc.le
  obtain ⟨Lip,hLip,hL⟩ := φ.exists_lipschitz_bound
  let M := 66 * physicalNoiseScale φ.radius φ.bound Lip
  have hφB := (abs_nonneg (φ.φ 0)).trans (φ.bounded 0)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (physicalNoiseScale_pos φ.radius_nonneg hφB hLip).le
  let S := 1+c^2*M
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let D := 1+A*(2*S+S^2)
  refine ⟨D,1+2*C,γ,by dsimp only [D]; positivity,le_add_of_nonneg_right (by positivity),hγ,?_⟩
  intro Ω _ P W B ε strength counterterm hB hε hStrength hClear hSize hTerm hr₁ hr₂ hr₃ x y u hu r U K ht Q amp
  let ξ (z : UnitTorus) (ω : Ω) := (φ.sample W ε ω z).re
  have hξCont (ω : Ω) : Continuous (fun z ↦ ξ z ω) := Complex.continuous_re.comp (φ.sample W ε ω).continuous
  have hξTest (z : UnitTorus) : ξ z =ᵐ[P] W.evaluate (microscopicNoiseTest hε φ.radius_nonneg
      φ.smooth.continuous.measurable φ.support φ.bounded z) := by
    filter_upwards [φ.sample_ae W hε z] with ω hω
    simpa only [ξ,Complex.ofReal_re] using congrArg Complex.re hω
  have hr : 0 < r := mul_pos hc hε
  let g := coupling strength ε
  let a := g * (M / ε ^ 2 * u) + |counterterm|
  have hg : 0 ≤ g := div_nonneg hStrength (Real.sqrt_nonneg _)
  have hu₀ := zero_le_one.trans hu
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let Bad (w : UnitTorus) := {ω | ∃ z, (M / ε ^ 2 * u) * Real.exp (γ * (dist z w / r)) < |ξ z ω|}
  have hBad (w : UnitTorus) : P (Bad w) ≤ ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
    have h := hTail hε φ.radius_nonneg hφB hLip hClear hr le_rfl w W φ.smooth.continuous.measurable
      φ.support φ.bounded hL ξ hξCont hξTest u hu
    have hM' : (66 * (physicalNoiseScale φ.radius φ.bound Lip / ε ^ 2)) = M / ε ^ 2 := by
      dsimp only [M]
      ring
    simpa only [hM', Bad] using h
  have hGap (ω : Ω) : physicalScreeningGapAt m hm hr (3 * δ) (U.operator ω) := by
    rw [show U.operator ω = initialEffectivePotential B strength ε counterterm (φ.sample W ε ω) from
      clampedScreeningInitial_operator_eq hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε) ω]
    exact physicalScreeningGapAt_of_initial_clamp hm hB hε hc hδsmall hSize hTerm (φ.sample W ε ω)
  have hLocal (w : UnitTorus) (ω : Ω) (hGood : ω ∉ Bad w) (z : UnitTorus) :
      |U.value (ω,z)| ≤ a * Real.exp (γ * (dist z w / r)) := by
    have hBound : |ξ z ω| ≤ (M / ε ^ 2 * u) * Real.exp (γ * (dist z w / r)) :=
      le_of_not_gt (fun hz ↦ hGood ⟨z,hz⟩)
    have hOne : 1 ≤ Real.exp (γ * (dist z w / r)) := Real.one_le_exp (by positivity)
    change |(clampedPotential B strength ε (φ.sample W ε ω) z).re - counterterm| ≤ _
    refine (abs_sub _ _).trans ((add_le_add_right (abs_clampedPotential_re_le hB strength _ z) _).trans ?_)
    change |g * ξ z ω| + |counterterm| ≤ _
    rw [abs_mul, abs_of_nonneg hg]
    calc
      _ ≤ g * ((M / ε ^ 2 * u) * Real.exp (γ * (dist z w / r))) +
          |counterterm| * Real.exp (γ * (dist z w / r)) := add_le_add (mul_le_mul_of_nonneg_left hBound hg)
          (le_mul_of_one_le_right (abs_nonneg _) hOne)
      _ = _ := by dsimp only [a]; ring
  have hSizeA : r ^ 2 * a ≤ (1+c^2*M) * (g + r ^ 2 * |counterterm|) * u := by
    have hId : r ^ 2 * a = c^2*M*g*u + r^2*|counterterm| := by
      dsimp only [r,a]
      field_simp [hε.ne']
      ring
    rw [hId]
    calc
      _ ≤ c^2*M*g*u + (r^2*|counterterm|)*u := add_le_add_left (le_mul_of_one_le_right (by positivity) hu) _
      _ ≤ _ := by
        have hNonneg : 0 ≤ (g + (c^2*M)*(r^2*|counterterm|)) * u := by positivity
        nlinarith only [hNonneg]
  let β := g+r^2*|counterterm|
  have hβ : 0 ≤ β := add_nonneg hg (by positivity)
  have hFinal (ω : Ω) (hx : ω ∉ Bad x) (hy : ω ∉ Bad y) : r^4*‖Q ω‖ ≤
      D*(amp+amp^2)*Real.exp (-(γ*(dist x y/r))) := by
    have h := hQ hr hr₁ hr₂ hr₃ U ω (hGap ω) x y ha ha (hLocal x ω hx) (hLocal y ω hy)
    simp only [neg_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have hScale : r^2*a ≤ S*β*u := hSizeA
    have h1 : r^2*a+r^2*a ≤ (2*S)*amp := by
      have h := mul_le_mul_of_nonneg_left hScale (show (0:ℝ) ≤ 2 by norm_num)
      dsimp only [amp]
      change _ ≤ (2*S)*(β*u)
      linarith only [h]
    have h2 : (r^2*a)*(r^2*a) ≤ S^2*amp^2 := by
      change _ ≤ S^2*(β*u)^2
      simpa only [pow_two] using (pow_le_pow_left₀ (mul_nonneg (sq_nonneg r) ha) hScale 2).trans_eq (by ring)
    have hQ : A*((r^2*a+r^2*a)+(r^2*a)*(r^2*a)) ≤ A*((2*S)*amp+S^2*amp^2) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA
    have hAmp : 0 ≤ amp := mul_nonneg hβ hu₀
    have hc₁ : A*(2*S) ≤ D := by dsimp only [D]; linarith only [mul_nonneg hA (sq_nonneg S)]
    have hc₂ : A*S^2 ≤ D := by dsimp only [D]; linarith only [mul_nonneg hA (show 0 ≤ 2*S by positivity)]
    calc
      _ ≤ A*((2*S)*amp+S^2*amp^2) := hQ
      _ = (A*(2*S))*amp+(A*S^2)*amp^2 := by ring
      _ ≤ D*amp+D*amp^2 := add_le_add (mul_le_mul_of_nonneg_right hc₁ hAmp)
        (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _))
      _ = _ := by ring
  have hCover : {ω | D*(amp+amp^2)*Real.exp (-(γ*(dist x y/r))) <
      r ^ 4 * ‖Q ω‖} ⊆ Bad x ∪ Bad y := by
    intro ω hω
    by_cases h : ω ∈ Bad x ∪ Bad y
    · exact h
    · exact False.elim ((not_lt.mpr (hFinal ω (fun hx ↦ h (Or.inl hx)) (fun hy ↦ h (Or.inr hy)))) hω)
  refine (measure_mono hCover).trans ((measure_union_le _ _).trans ((add_le_add (hBad x) (hBad y)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hPos := Real.exp_pos (-(u ^ 2))
  nlinarith only [hPos]

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialPhysicalMarkedKernel_tail (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hα : 0 < α) (hc : 0 < c) :
    ∃ D C γ : ℝ, 0 < D ∧ 1 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 ≤ strength → ε * (2 * (φ.radius + 3)) < 1 →
      B * c ^ 2 ≤ 1 / 8 → |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 →
      c * ε ≤ 1 → 2 * Real.pi * (c * ε) ≤ 1 → 2 * (α * (c * ε) ^ 2) ≤ 1 →
      ∀ (x y : UnitTorus) (u : ℝ), 1 ≤ u →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let Q (ω : Ω) := physicalHeatSmoothedKernel ht (effectiveMarked K (U.operator ω)-1) (x,y)
      P {ω | D * (coupling strength ε + r ^ 2 * |counterterm|+(coupling strength ε + r ^ 2 * |counterterm|)^2) * u^2 *
        Real.exp (-(γ * (dist x y / r))) < r ^ 4 * ‖Q ω‖} ≤ ENNReal.ofReal (C * Real.exp (-(u ^ 2))) := by
  obtain ⟨D,C,γ,hD,hC,hγ,hTail⟩ := φ.exists_initialPhysicalMarkedKernel_two_terms_tail hm hδ hδsmall hα hc
  refine ⟨D,C,γ,hD,hC,hγ,?_⟩
  intro Ω _ P W B ε strength counterterm hB hε hStrength hClear hSize hTerm hr₁ hr₂ hr₃ x y u hu r U K ht Q
  let β := coupling strength ε+r^2*|counterterm|
  have hβ : 0 ≤ β := add_nonneg (div_nonneg hStrength (Real.sqrt_nonneg _)) (by positivity)
  have hu₂ : u ≤ u^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hu) (sub_nonneg.mpr hu)]
  have hScale : β*u+(β*u)^2 ≤ (β+β^2)*u^2 := by
    have h := mul_le_mul_of_nonneg_left hu₂ hβ
    nlinarith only [h]
  refine (measure_mono ?_).trans (hTail W hB hε hStrength hClear hSize hTerm hr₁ hr₂ hr₃ x y u hu)
  intro ω hω
  change D*(β+β^2)*u^2*Real.exp (-(γ*(dist x y/r))) < r^4*‖Q ω‖ at hω
  change D*(β*u+(β*u)^2)*Real.exp (-(γ*(dist x y/r))) < r^4*‖Q ω‖
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale hD.le)
    (Real.exp_nonneg (-(γ*(dist x y/r))))
  exact (h.trans_eq (by ring)).trans_lt hω

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialPhysicalMarkedKernel_eLpNorm (φ : UnitTorusMollifier)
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
      eLpNorm Q p P ≤ ENNReal.ofReal (C * r⁻¹^4 * (coupling strength ε + r ^ 2 * |counterterm|+(coupling strength ε + r ^ 2 * |counterterm|)^2) *
        p * Real.exp (-(γ * (dist x y / r)))) := by
  obtain ⟨D,A,γ,hD,hA,hγ,hTail⟩ := φ.exists_initialPhysicalMarkedKernel_tail hm hδ hδsmall hα hc
  let C := (1 + A * Real.exp 1)^2 * D * 2
  have hC : 0 < C := by
    have hA₀ := zero_lt_one.trans_le hA
    unfold C
    positivity
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ P _ W B ε strength counterterm hB hε hStrength hε₁ hClear hSize hTerm hr₁ hr₂ hr₃ x y p hp r U K ht Q
  have hr : 0 < r := mul_pos hc hε
  let g := coupling strength ε
  have hg : 0 < g := div_pos hStrength (Real.sqrt_pos.mpr (logCutoff_pos hε hε₁))
  let a := g + r ^ 2 * |counterterm|
  have ha : 0 < a := add_pos_of_pos_of_nonneg hg (by positivity)
  let z := γ * (dist x y / r)
  let M := Real.sqrt D * r⁻¹^2 * Real.sqrt (a+a^2) * Real.exp (-(z / 2))
  have hM : 0 < M := by unfold M; positivity
  have hM₂ : M^2 = D * r⁻¹^4 * (a+a^2) * Real.exp (-z) := by
    simp only [M,mul_pow,Real.sq_sqrt hD.le,Real.sq_sqrt (show 0 ≤ a+a^2 by positivity),← pow_mul]
    rw [pow_two (Real.exp (-(z / 2))), ← Real.exp_add, show -(z / 2) + -(z / 2) = -z by ring]
  let J (ω : Ω) := effectiveMarked K (U.operator ω)-1
  have hJ (f : UnitTorusL2) : Measurable (fun ω => J ω f) := by
    change Measurable (fun ω => effectiveMarked K (U.operator ω) f-f)
    exact ((U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).snd.fst).sub_const _
  have hMQ : Measurable Q := by
    change Measurable (fun ω => innerSL ℂ (physicalHeatVector ht x) (J ω (physicalHeatVector ht y)))
    exact (innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hJ (physicalHeatVector ht y))
  have hQ (u : ℝ) (hu : 1 ≤ u) : P {ω | M^2 * u^2 < ‖Q ω‖} ≤ ENNReal.ofReal (A * Real.exp (-(u ^ 2))) := by
    refine (measure_mono ?_).trans (hTail W hB hε hStrength.le hClear hSize hTerm hr₁ hr₂ hr₃ x y u hu)
    intro ω hω
    change M^2*u^2 < ‖Q ω‖ at hω
    change D * (a+a^2) * u^2 * Real.exp (-z) < r^4 * ‖Q ω‖
    have hA := mul_lt_mul_of_pos_left hω (pow_pos hr 4)
    rwa [hM₂, show r^4 * (D*r⁻¹^4*(a+a^2)*Real.exp (-z)*u^2) = D*(a+a^2)*u^2*Real.exp (-z) by
      rw [inv_pow]; field_simp [hr.ne']; ring] at hA
  refine (eLpNorm_le_of_square_envelope_tail P hMQ hM hA hQ hp).trans_eq ?_
  rw [hM₂]
  congr 1
  dsimp only [C,z,a,g]
  ring

end FixedMass
