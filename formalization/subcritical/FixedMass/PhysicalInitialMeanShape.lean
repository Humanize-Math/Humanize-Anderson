import FixedMass.PhysicalInitialQuadraticTail
import FixedMass.PhysicalRoughWeight
import FixedMass.PhysicalHeatCumulantMass
import FixedMass.InitialMean

/-! Weighted initialization of the mean shape from the actual quadratic
resolvent correction at the microscopic radius. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ContinuousMap ENNReal FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000 in
theorem integral_initialMultiplicationSmoothedKernel_eq_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {B ε t : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (ht : 0 < t) (strength C : ℝ) (x y : UnitTorus) :
    (∫ ω, physicalHeatSmoothedKernel ht (initialEffectivePotential B strength ε C (φ.sample W ε ω)) (x,y) ∂P) =
      ((-C * compactTorusHeat4 1 (t+t) (x-y) : ℝ) : ℂ) := by
  let g := unitHeatNoiseTest ht x y
  let Y (ω : Ω) (z : UnitTorus) := initialClampedValue φ W B strength ε ω z
  let F (q : Ω × UnitTorus) := g q.2 * (Y q.1 q.2 - C)
  have hY : Measurable (uncurry Y) := measurable_initialClampedValue φ W B strength ε
  have hBd (ω : Ω) (z : UnitTorus) : |Y ω z| ≤ B/ε^2 := initialClampedValue_abs_le φ W hB strength ε ω z
  have hF : Measurable F := (g.continuous.measurable.comp measurable_snd).mul (hY.sub_const _)
  have hInt : Integrable F (P.prod (volume : Measure UnitTorus)) := by
    refine (integrable_const (‖g‖*(B/ε^2+|C|))).mono' hF.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [show F q = g q.2*(Y q.1 q.2-C) from rfl, norm_mul,Real.norm_eq_abs (Y q.1 q.2-C)]
    exact mul_le_mul (g.norm_coe_le_norm _) ((abs_sub _ _).trans (add_le_add_right (hBd q.1 q.2) _))
      (abs_nonneg _) (norm_nonneg _)
  have hSection (ω : Ω) :
      physicalHeatSmoothedKernel ht (initialEffectivePotential B strength ε C (φ.sample W ε ω)) (x,y) =
        ((∫ z, F (ω,z) : ℝ) : ℂ) := by
    rw [initialEffectivePotential,physicalHeatSmoothedKernel_mul_eq_integral,← integral_complex_ofReal]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by
      simp only [F,g,Y,initialClampedValue,ContinuousMap.sub_apply,ContinuousMap.const_apply,Complex.ofReal_mul,Complex.ofReal_sub]
      rfl
  have hMean (z : UnitTorus) : (∫ ω, F (ω,z) ∂P) = -C * g z := by
    have hMeas : Measurable (fun ω ↦ Y ω z) := hY.comp (measurable_id.prodMk measurable_const)
    have hI : Integrable (fun ω ↦ Y ω z) P := (integrable_const (B/ε^2)).mono'
      hMeas.aestronglyMeasurable (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBd ω z)
    change (∫ ω, g z * (Y ω z - C) ∂P) = -C * g z
    rw [integral_const_mul,integral_sub hI (integrable_const C)]
    rw [show (∫ ω, Y ω z ∂P) = 0 from integral_initialClampedValue φ W hB strength hε z]
    simp only [integral_const,measureReal_univ_eq_one,one_smul,zero_sub]
    ring
  have hg : (∫ z, g z) = compactTorusHeat4 1 (t+t) (x-y) := by
    change (∫ z, compactTorusHeat4 1 t (x-z)*compactTorusHeat4 1 t (y-z)) = _
    have he (z : UnitTorus) : compactTorusHeat4 1 t (y-z) = compactTorusHeat4 1 t (z-y) := by
      rw [show y-z = -(z-y) by abel,compactTorusHeat4_even]
    simp_rw [he]
    exact compactTorusHeat4_semigroup 1 ht ht x y
  simp_rw [hSection]
  rw [integral_complex_ofReal,integral_integral_swap hInt]
  simp_rw [hMean]
  rw [integral_const_mul,hg]

set_option maxHeartbeats 1300000 in
theorem UnitTorusMollifier.exists_initialQuadraticMean_weighted (φ : UnitTorusMollifier)
    {m δ α c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 4) (hα : 0 < α) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {B ε strength counterterm : ℝ}
      (hB : 0 ≤ B) (hε : 0 < ε), 0 < strength → ε < 1 → ε * (2 * (φ.radius + 3)) < 1 →
      B * c ^ 2 ≤ 1 / 8 → |counterterm| * (c * ε) ^ 2 ≤ 1 / 8 →
      c * ε ≤ 1 → 2 * Real.pi * (c * ε) ≤ 1 → 2 * (α * (c * ε) ^ 2) ≤ 1 →
      let r := c * ε
      let U := clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos (mul_pos hc hε) 2)
      let ht := mul_pos hα (sq_pos_of_pos (mul_pos hc hε))
      let G (y : UnitTorus) : ℂ := ∫ ω, (physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (0,y) -
        physicalHeatSmoothedKernel ht (U.operator ω) (0,y)) ∂P
      ENNReal.ofReal (r ^ 2) * (∫⁻ y : UnitTorus, ENNReal.ofReal (uvScaledRelativeWeight r 8 y) * ‖G y‖ₑ) ≤
        ENNReal.ofReal (C * (coupling strength ε + r ^ 2 * |counterterm|)^2) := by
  obtain ⟨B,γ,hB,hγ,hQ⟩ := φ.exists_initialEffectiveQuadraticKernel_eLpNorm hm hδ hδsmall hα hc
  obtain ⟨D,hD,hInt⟩ := exists_unitHaar_lintegral_weight_exp_distance_le hγ 8
  refine ⟨B*D,mul_nonneg hB.le hD,?_⟩
  intro Ω _ P _ W M ε strength counterterm hM hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hr₃ r U K ht G
  have hr : 0 < r := mul_pos hc hε
  let a := coupling strength ε + r^2*|counterterm|
  let Q (y : UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (effectivePotential K (U.operator ω)) (0,y) -
    physicalHeatSmoothedKernel ht (U.operator ω) (0,y)
  have hG (y : UnitTorus) : ‖G y‖ₑ ≤ ENNReal.ofReal (B*r⁻¹^6*a^2*Real.exp (-γ*(dist y 0/r))) := by
    have h := hQ W hM hε hStrength hε₁ hClear hSize hTerm hr₁ hπ hr₃ (0 : UnitTorus) y 1 Nat.one_pos
    change eLpNorm (Q y) (1 : ℕ) P ≤ _ at h
    simp only [Nat.cast_one, mul_one, dist_comm (0 : UnitTorus) y] at h
    refine (enorm_integral_le_lintegral_enorm (μ := P) (Q y)).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    simpa only [neg_mul] using h
  have hCoef : 0 ≤ B*r⁻¹^6*a^2 := by positivity
  let f (y : UnitTorus) := ENNReal.ofReal (uvScaledRelativeWeight r 8 y * Real.exp (-γ*(dist y 0/r)))
  have hF : Measurable f := ((uvScaledRelativeWeight_continuous r 8 1).measurable.mul
    (Real.continuous_exp.measurable.comp (((measurable_id.dist measurable_const).div_const r).const_mul (-γ)))).ennreal_ofReal
  have hDom (y : UnitTorus) : ENNReal.ofReal (uvScaledRelativeWeight r 8 y) * ‖G y‖ₑ ≤
      ENNReal.ofReal (B*r⁻¹^6*a^2) * f y := by
    refine (mul_le_mul_left' (hG y) _).trans_eq ?_
    change ENNReal.ofReal (uvScaledRelativeWeight r 8 y) *
      ENNReal.ofReal (B*r⁻¹^6*a^2*Real.exp (-γ*(dist y 0/r))) =
        ENNReal.ofReal (B*r⁻¹^6*a^2) *
          ENNReal.ofReal (uvScaledRelativeWeight r 8 y * Real.exp (-γ*(dist y 0/r)))
    rw [← ENNReal.ofReal_mul (zero_le_one.trans (uvScaledRelativeWeight_one_le hr 8 y)),
      ← ENNReal.ofReal_mul hCoef]
    congr 1
    ring
  refine (mul_le_mul_left' (lintegral_mono hDom) _).trans ?_
  rw [lintegral_const_mul _ hF]
  refine (mul_le_mul_left' (mul_le_mul_left' (hInt hr) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hCoef, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  rw [inv_pow]
  field_simp [hr.ne']
  ring

end FixedMass
