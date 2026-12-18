import FixedMass.ShiftedLaw
import FixedMass.GaussianProbeSplit
import FixedMass.PhysicalScreeningGaussianLaw

open MeasureTheory ProbabilityTheory PAM4D CountertermShift Filter
open scoped FixedMass Topology InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- This equality also holds at a pole because the two bounded factors agree. -/
theorem inverseVersion_shift_counterterm (m : ℝ) (hm : 0 < m)
    (strength ε C a : ℝ) (u : C(UnitTorus, ℂ)) :
    fixedMassInverseVersion m hm strength ε (C + coupling strength ε * a) u =
      fixedMassInverseVersion m hm strength ε C (u + ContinuousMap.const UnitTorus ((-a : ℝ) : ℂ)) := by
  have he : fixedMassFactor m hm strength ε (C + coupling strength ε * a) u =
      fixedMassFactor m hm strength ε C (u + ContinuousMap.const UnitTorus ((-a : ℝ) : ℂ)) := by
    ext f : 1
    rw [fixedMassFactor_apply, fixedMassFactor_apply, fixedMassOperator_shift_counterterm]
  unfold fixedMassInverseVersion
  rw [he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- At each positive cutoff the shift is a one-dimensional change of measure.
Only the bounded test needs to be integrable. -/
theorem integral_inverseVersion_shift_counterterm
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (strength C a : ℝ)
    {F : UnitTorusOperator → ℝ} (hF : Measurable F) (hb : ∃ K, ∀ T, ‖F T‖ ≤ K) :
    (∫ ω, F (fixedMassInverseVersion m hm strength ε (C + coupling strength ε * a)
      (φ.sample W ε ω)) ∂P) =
    ∫ ω, F (fixedMassInverseVersion m hm strength ε C (φ.sample W ε ω)) *
      weight a (W.evaluate (torusConstantNoiseTest 1) ω) ∂P := by
  let R := unitTorusMollifiedResidual φ W ε
  let Z := W.evaluate (torusConstantNoiseTest 1)
  let addMode (p : C(UnitTorus, ℂ) × ℝ) := p.1 + ContinuousMap.const UnitTorus (p.2 : ℂ)
  let T (p : C(UnitTorus, ℂ) × ℝ) := fixedMassInverseVersion m hm strength ε C (addMode p)
  have hc : Continuous addMode := continuous_fst.add (continuous_unitTorusConstantNoise.comp continuous_snd)
  have hT : Measurable T := (measurable_fixedMassInverseVersion _ _ _ _ _).comp hc.measurable
  haveI : IsProbabilityMeasure (P.map R) :=
    isProbabilityMeasure_map (measurable_unitTorusMollifiedResidual φ W ε).aemeasurable
  obtain ⟨K,hK⟩ := hb
  have h := integral_translate_of_decomposition (μ := P.map R) (R := R) (Z := Z)
    (measurePreserving_unitTorusMollifiedResidual_constant φ W hε) a
    (hF.comp hT) ⟨K, fun p => hK (T p)⟩
  have h0 (ω : Ω) : addMode (R ω,Z ω) = φ.sample W ε ω :=
    unitTorusMollifiedResidual_add_constant φ W ε ω
  have h1 (ω : Ω) : addMode (R ω,Z ω - a) =
      φ.sample W ε ω + ContinuousMap.const UnitTorus ((-a : ℝ) : ℂ) := by
    rw [← h0 ω]
    ext x
    simp only [addMode, ContinuousMap.add_apply, ContinuousMap.const_apply,
      Complex.ofReal_sub, Complex.ofReal_neg]
    abel
  simp only [Function.comp_apply, T, h0, h1] at h
  simp_rw [inverseVersion_shift_counterterm]
  exact h

/-- The coefficient of the standard normal coordinate in the limiting matrix element. -/
def shiftCoefficient (m strength : ℝ) (hm : 0 < m) (f k : UnitTorusL2) : ℝ :=
  (beta strength)⁻¹ * (@inner ℂ UnitTorusL2 _ f (bareGreen m hm (bareGreen m hm k))).re

/-- The matrix element of the normalized inverse at counterterm c. -/
def inverseProbe (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (f k : UnitTorusL2) (ε c : ℝ) (ω : Ω) : ℝ :=
  normalizedMatrix m strength ε hm
    (fixedMassInverseVersion m hm strength ε c (φ.sample W ε ω)) f k

/-- Assume joint convergence of the unshifted matrix element and the constant mode.
In the limit the residual has law μ and is independent of that mode.
The same conclusion holds for a varying shift, with the correction shown below. -/
theorem tendsto_shifted_inverseProbe
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (f k : UnitTorusL2)
    (C a : ℝ → ℝ) {d : ℝ} (ha : Tendsto a cutoffFilter (𝓝 d))
    {p : ℝ → ProbabilityMeasure (ℝ × ℝ)} {q : ProbabilityMeasure (ℝ × ℝ)}
    (hp : ∀ᶠ ε in cutoffFilter, MeasurePreserving
      (fun ω => (W.evaluate (torusConstantNoiseTest 1) ω,
        inverseProbe φ W hm strength f k ε (C ε) ω)) P (p ε : Measure (ℝ × ℝ)))
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hq : MeasurePreserving
      (fun x : ℝ × ℝ => (x.2, x.1 + x.2 * shiftCoefficient m strength hm f k))
      (μ.prod (gaussianReal 0 1)) (q : Measure (ℝ × ℝ)))
    (h : Tendsto p cutoffFilter (𝓝 q)) (b : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun ε => ∫ ω, b (inverseProbe φ W hm strength f k ε
      (C ε + coupling strength ε * a ε) ω) ∂P) cutoffFilter
      (𝓝 (∫ x, b (x.2 - d * shiftCoefficient m strength hm f k) ∂(q : Measure (ℝ × ℝ)))) := by
  let Z := W.evaluate (torusConstantNoiseTest 1)
  let r := shiftCoefficient m strength hm f k
  have hZ : P.map Z = gaussianReal 0 1 := by
    have hc : ‖torusConstantNoiseTest 1‖ = 1 := by
      have hh := torusConstantNoiseTest_inner_self (L := 1)
      rw [real_inner_self_eq_norm_sq] at hh
      nlinarith [norm_nonneg (torusConstantNoiseTest 1)]
    exact (whiteNoise_eval_unitLaw W _ hc).trans uvNormalMeasure_eq_gaussian
  have ht := tendsto_translate_test (Z := Z)
    (X := fun ε => inverseProbe φ W hm strength f k ε (C ε))
    (G := fun x : ℝ × ℝ => x.1 + x.2 * r) hZ hp hq h ha b
  have hlim : (∫ x, b (x.2 - d * r) ∂(q : Measure (ℝ × ℝ))) =
      ∫ x, b (x.1 + (x.2 - d) * r) ∂μ.prod (gaussianReal 0 1) := by
    have hb : Continuous (fun x : ℝ × ℝ => b (x.2 - d * r)) :=
      b.continuous.comp (continuous_snd.sub continuous_const)
    rw [← hq.map_eq, integral_map hq.measurable.aemeasurable hb.aestronglyMeasurable]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change b (x.1 + x.2 * r - d * r) = b (x.1 + (x.2 - d) * r)
    congr 1
    ring
  rw [hlim]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
  let F (T : UnitTorusOperator) := b (normalizedMatrix m strength ε hm T f k)
  have hF : Measurable F :=
    (b.continuous.comp (continuous_normalizedMatrix _ _ _ _ _ _)).measurable
  exact (integral_inverseVersion_shift_counterterm φ W hm hε strength (C ε) (a ε)
    hF ⟨‖b‖, fun T => b.norm_coe_le_norm _⟩).symm

/-- For one pair of real tests, the unshifted joint convergence implies
a deterministic change of the limit by -d times the shift coefficient.
The Gaussian law uses a second independent copy of the input noise. -/
theorem tendsto_counterterm_shift
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m : ℝ} (hm : 0 < m) (strength : ℝ) (f k : UnitTorusL2)
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm f x).im = 0)
    (hk : ∀ᵐ x ∂(volume : Measure UnitTorus), (bareGreen m hm k x).im = 0)
    (hg : MemLp (fun x => (bareGreen m hm f x).re * (bareGreen m hm k x).re)
      2 (volume : Measure UnitTorus))
    (C a : ℝ → ℝ) {d : ℝ} (ha : Tendsto a cutoffFilter (𝓝 d))
    {p : ℝ → ProbabilityMeasure (ℝ × ℝ)} {q : ProbabilityMeasure (ℝ × ℝ)}
    (hp : ∀ᶠ ε in cutoffFilter, MeasurePreserving
      (fun ω => (W.evaluate (torusConstantNoiseTest 1) ω,
        inverseProbe φ W hm strength f k ε (C ε) ω)) P (p ε : Measure (ℝ × ℝ)))
    (hq : (P.prod P).map (fun ω => (W.evaluate (torusConstantNoiseTest 1) ω.1,
      W.evaluate ((beta strength)⁻¹ • greenProductTest m hm f k hg) ω.1 +
      W.evaluate (independentCoefficient (beta strength) • greenProductTest m hm f k hg) ω.2)) =
        (q : Measure (ℝ × ℝ)))
    (h : Tendsto p cutoffFilter (𝓝 q)) (b : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun ε => ∫ ω, b (inverseProbe φ W hm strength f k ε
      (C ε + coupling strength ε * a ε) ω) ∂P) cutoffFilter
      (𝓝 (∫ x, b (x.2 - d * shiftCoefficient m strength hm f k) ∂(q : Measure (ℝ × ℝ)))) := by
  let g := greenProductTest m hm f k hg
  obtain ⟨μ,hμ,hpair⟩ := split_gaussian_probe W ((beta strength)⁻¹ • g)
    (independentCoefficient (beta strength) • g)
  letI : IsProbabilityMeasure μ := hμ
  have hc : ⟪unitConstantMode, (beta strength)⁻¹ • g⟫_ℝ = shiftCoefficient m strength hm f k := by
    rw [real_inner_smul_right, inner_unitConstant_greenProductTest m hm f k hf hk hg]
    rfl
  rw [hc] at hpair
  exact tendsto_shifted_inverseProbe φ W hm strength f k C a ha hp (μ := μ)
    ⟨measurable_snd.prodMk (measurable_fst.add (measurable_snd.mul_const _)), hpair.trans hq⟩ h b

end FixedMass
