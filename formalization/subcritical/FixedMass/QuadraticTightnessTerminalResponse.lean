import FixedMass.QuadraticTightnessTerminalCumulants
import FixedMass.ActivationFreshMarks
import FixedMass.ActivationScore
import FixedMass.PhysicalTruncation
import FixedMass.ScreeningJumpFlow
import PAM4D.BoundedKernelHilbertSchmidt
import PAM4D.TorusNumericalPositivity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.BoundedVariation

/-!
# Terminal response in the constant Gaussian direction

The clamp need only be strongly differentiable on the propagated test
direction. Norm continuity of the clamped perturbations controls the
inverse factors in the resolvent identity.
-/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate ContinuousMap InnerProductSpace NNReal Topology

namespace FixedMass
noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem effectivePotential_sub_of_perturbations
    {A : Type*} [Ring A] (K U U' : A)
    (hU : IsUnit (1 - U * K)) (hU' : IsUnit (1 - U' * K)) :
    effectivePotential K U' - effectivePotential K U =
      Ring.inverse (1 - U' * K) * (U' - U) * (1 + K * effectivePotential K U) := by
  let V := effectivePotential K U
  let V' := effectivePotential K U'
  let D := 1 - U * K
  let D' := 1 - U' * K
  let B' := Ring.inverse D'
  have hV : D * V = U := by
    change D * (Ring.inverse D * U) = U
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hU, one_mul]
  have hV' : D' * V' = U' := by
    change D' * (Ring.inverse D' * U') = U'
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hU', one_mul]
  have hD : D' = D - (U' - U) * K := by
    dsimp only [D', D]
    noncomm_ring
  have hQ : D' * (V' - V) = (U' - U) * (1 + K * V) := calc
    _ = U' - D' * V := by rw [mul_sub, hV']
    _ = U' - (D * V - (U' - U) * K * V) := by rw [hD, sub_mul]
    _ = _ := by rw [hV]; noncomm_ring
  change V' - V = B' * (U' - U) * (1 + K * V)
  rw [mul_assoc, ← hQ, ← mul_assoc, Ring.inverse_mul_cancel _ hU', one_mul]

/-- Differentiate the effective potential on one test from strong
differentiability of the perturbation on its propagated test. -/
theorem hasDerivAt_effectivePotential_apply_of_strong
    (K : UnitTorusOperator) (U : ℝ → UnitTorusOperator) (s : ℝ)
    (hU : ContinuousAt U s) (hUnit : IsUnit (1 - U s * K))
    (f d : UnitTorusL2)
    (hStrong : let v := (1 + K * effectivePotential K (U s) : UnitTorusOperator) f
      HasDerivAt (fun t ↦ U t v) d s) :
    HasDerivAt (fun t ↦ effectivePotential K (U t) f) (Ring.inverse (1 - U s * K) d) s := by
  let A (t : ℝ) := 1 - U t * K
  let B (t : ℝ) := Ring.inverse (A t)
  let V (t : ℝ) := effectivePotential K (U t)
  let v := (1 + K * V s : UnitTorusOperator) f
  have hA : ContinuousAt A s := continuousAt_const.sub (hU.mul continuousAt_const)
  have hUnitA : IsUnit (A s) := hUnit
  obtain ⟨a, ha⟩ := hUnitA
  have hB : ContinuousAt B s := by
    have h := NormedRing.inverse_continuousAt a
    rw [ha] at h
    exact h.comp hA
  have hShift : Tendsto (fun u : ℝ ↦ s + u) (𝓝[≠] 0) (𝓝 s) := by
    have h : Tendsto (fun u : ℝ ↦ s + u) (𝓝 0) (𝓝 (s + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa only [add_zero] using h.mono_left nhdsWithin_le_nhds
  have hNearby : ∀ᶠ u in 𝓝[≠] (0 : ℝ), IsUnit (A (s + u)) :=
    (hA.tendsto.comp hShift).eventually
      ((Units.isOpen (R := UnitTorusOperator)).mem_nhds hUnit)
  have hSlope : Tendsto (fun t : ℝ ↦ t⁻¹ • (U (s + t) v - U s v)) (𝓝[≠] 0) (𝓝 d) :=
    hStrong.tendsto_slope_zero
  have hEval : Continuous (fun p : UnitTorusOperator × UnitTorusL2 ↦ p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hLimit := (hEval.tendsto (B s, d)).comp ((hB.tendsto.comp hShift).prodMk_nhds hSlope)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine hLimit.congr' ?_
  filter_upwards [hNearby] with t ht
  have hDiff := effectivePotential_sub_of_perturbations K (U s) (U (s + t)) hUnit ht
  change B (s + t) (t⁻¹ • (U (s + t) v - U s v)) = t⁻¹ • (V (s + t) f - V s f)
  rw [show V (s + t) f - V s f = (V (s + t) - V s) f from rfl, hDiff]
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.map_smul_of_tower, B, v, V, A]

/-- The response of a diagonal quadratic form is the strong derivative
paired against the propagated test, as in the marked kernel identity. -/
theorem hasDerivAt_effectivePotential_quadratic_of_strong
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : ℝ → UnitTorusOperator) (s : ℝ) (hU : ContinuousAt U s)
    (hUnit : IsUnit (1 - U s * cutoffGreen m τ hm hτ))
    (hSym : ∀ x y, ⟪U s x, y⟫_ℂ = ⟪x, U s y⟫_ℂ)
    (f d : UnitTorusL2)
    (hStrong : let K := cutoffGreen m τ hm hτ
      let v := (1 + K * effectivePotential K (U s) : UnitTorusOperator) f
      HasDerivAt (fun t ↦ U t v) d s) :
    let K := cutoffGreen m τ hm hτ
    let v := (1 + K * effectivePotential K (U s) : UnitTorusOperator) f
    HasDerivAt (fun t ↦ (⟪f, effectivePotential K (U t) f⟫_ℂ).re) (⟪v, d⟫_ℂ).re s := by
  let K := cutoffGreen m τ hm hτ
  let V := effectivePotential K (U s)
  let B := Ring.inverse (1 - U s * K)
  let R := screenedInverse m τ hm hτ (U s)
  let v := (1 + K * V : UnitTorusOperator) f
  have hB : B = 1 + U s * R := by
    have h := Ring.mul_inverse_cancel _ hUnit
    change (1 - U s * K) * B = 1 at h
    rw [sub_mul, one_mul, mul_assoc] at h
    exact eq_add_of_sub_eq h
  have hKV : K * V = R * U s := (mul_assoc K B (U s)).symm
  have hRv := domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm hτ hUnit)
    (screenedOperator_inner_symmetric hm hτ (U s) hSym)
  have hAdj : ⟪f, B d⟫_ℂ = ⟪v, d⟫_ℂ := by
    change ⟪f, B d⟫_ℂ = ⟪(1 + K * V : UnitTorusOperator) f, d⟫_ℂ
    rw [hB, hKV]
    change ⟪f, d + U s (R d)⟫_ℂ = ⟪f + R (U s f), d⟫_ℂ
    rw [inner_add_right, inner_add_left, hRv, hSym]
  let L : UnitTorusL2 →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ f).restrictScalars ℝ)
  have h := L.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_effectivePotential_apply_of_strong K U s hU hUnit f d hStrong)
  change HasDerivAt (fun t ↦ (⟪f, effectivePotential K (U t) f⟫_ℂ).re) (⟪f, B d⟫_ℂ).re s at h
  exact h.congr_deriv (congrArg Complex.re hAdj)

/-- Dominated convergence for differentiation of bounded multipliers on
the physical Haar space. The derivative symbol may be discontinuous, as
it is for the indicator left by clipping the microscopic potential. -/
theorem hasDerivAt_multiplier_apply_of_ae
    (U : ℝ → UnitTorusOperator) (D : UnitTorusOperator)
    (a : ℝ → UnitTorus → ℂ) (a' : UnitTorus → ℂ) (s : ℝ) (v : UnitTorusL2)
    (hU : ∀ t, ⇑(U t v) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ a t x * v x)
    (hD : ⇑(D v) =ᵐ[(volume : Measure UnitTorus)] fun x ↦ a' x * v x)
    (hDeriv : ∀ᵐ x ∂(volume : Measure UnitTorus), HasDerivAt (fun t ↦ a t x) (a' x) s)
    {K : ℝ}
    (hLipschitz : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂(volume : Measure UnitTorus),
      ‖t⁻¹ • (a (s + t) x - a s x)‖ ≤ K)
    (hBound : ∀ᵐ x ∂(volume : Measure UnitTorus), ‖a' x‖ ≤ K) :
    HasDerivAt (fun t ↦ U t v) (D v) s := by
  let Z (t : ℝ) := t⁻¹ • (U (s + t) v - U s v) - D v
  let z (t : ℝ) (x : UnitTorus) := (t⁻¹ • (a (s + t) x - a s x) - a' x) * v x
  have hZ (t : ℝ) : ⇑(Z t) =ᵐ[(volume : Measure UnitTorus)] z t := by
    filter_upwards [Lp.coeFn_sub (t⁻¹ • (U (s + t) v - U s v)) (D v),
      Lp.coeFn_smul t⁻¹ (U (s + t) v - U s v), Lp.coeFn_sub (U (s + t) v) (U s v),
      hU (s + t), hU s, hD] with x h₁ h₂ h₃ h₄ h₅ h₆
    change (t⁻¹ • (U (s + t) v - U s v) - D v) x = z t x
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆,
      ← sub_mul, ← smul_mul_assoc, ← sub_mul]
  have hSquare : Tendsto (fun t ↦ ‖Z t‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hId (t : ℝ) : ‖Z t‖ ^ 2 = ∫ x, ‖z t x‖ ^ 2 := by
      rw [← complexL2_integral_norm_sq]
      exact integral_congr_ae ((hZ t).mono fun x hx ↦ congrArg (fun y : ℂ ↦ ‖y‖ ^ 2) hx)
    simp_rw [hId]
    have hDCT : Tendsto (fun t ↦ ∫ x, ‖z t x‖ ^ 2) (𝓝[≠] (0 : ℝ))
        (𝓝 (∫ _ : UnitTorus, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x ↦ (2 * K) ^ 2 * ‖v x‖ ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun t ↦
          (((Lp.aestronglyMeasurable (Z t)).norm.pow 2).congr
            ((hZ t).mono fun x hx ↦ congrArg (fun y : ℂ ↦ ‖y‖ ^ 2) hx))
      · filter_upwards [hLipschitz] with t ht
        filter_upwards [ht, hBound] with x hx hd
        have hDiff : ‖t⁻¹ • (a (s + t) x - a s x) - a' x‖ ≤ 2 * K :=
          (norm_sub_le _ _).trans (by linarith only [hx, hd])
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        change ‖(t⁻¹ • (a (s + t) x - a s x) - a' x) * v x‖ ^ 2 ≤ _
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hDiff _) (sq_nonneg _)
      · exact ((Lp.memLp v).integrable_norm_pow' (p := 2)).const_mul _
      · refine hDeriv.mono fun x hx ↦ ?_
        have hSub := hx.tendsto_slope_zero.sub (tendsto_const_nhds (x := a' x))
        have hMul := hSub.mul_const (v x)
        have h := hMul.norm.pow 2
        simpa only [z, sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
    simpa only [integral_zero] using hDCT
  have hNorm : Tendsto (fun t ↦ ‖Z t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hSquare
    change Tendsto (fun t ↦ Real.sqrt (‖Z t‖ ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt 0)) at h
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr hNorm)

/-- Away from the two clipping levels the derivative of the clipped
affine line is exactly its slope times the interior indicator. -/
theorem hasDerivAt_scalarClamp_affine {b : ℝ} (hb : 0 ≤ b) (g c s : ℝ)
    (hKink : |g * (c + s)| ≠ b) :
    HasDerivAt (fun t ↦ max (-b) (min b (g * (c + t))))
      (if |g * (c + s)| < b then g else 0) s := by
  let a (t : ℝ) := g * (c + t)
  have ha : HasDerivAt a g s := by
    simpa only [zero_add, mul_one] using (((hasDerivAt_const s c).add (hasDerivAt_id s)).const_mul g)
  by_cases h : |a s| < b
  · rw [if_pos h]
    have hNear : ∀ᶠ t in 𝓝 s, |a t| < b :=
      ha.continuousAt.abs (Iio_mem_nhds h)
    exact ha.congr_of_eventuallyEq (hNear.mono fun t ht ↦ by
      have h := abs_lt.mp ht
      change max (-b) (min b (a t)) = a t
      rw [min_eq_right h.2.le, max_eq_right h.1.le])
  · rw [if_neg h]
    have hOutside : b < |a s| := lt_of_le_of_ne (le_of_not_gt h) hKink.symm
    rcases lt_or_ge (a s) 0 with hneg | hpos
    · have hBelow : a s < -b := by rw [abs_of_neg hneg] at hOutside; linarith
      have hNear : ∀ᶠ t in 𝓝 s, a t < -b := ha.continuousAt (Iio_mem_nhds hBelow)
      exact (hasDerivAt_const s (-b)).congr_of_eventuallyEq (hNear.mono fun t ht ↦ by
        have hmin : min b (a t) ≤ -b := (min_le_right _ _).trans ht.le
        change max (-b) (min b (a t)) = -b
        rw [max_eq_left hmin])
    · have hAbove : b < a s := by simpa only [abs_of_nonneg hpos] using hOutside
      have hNear : ∀ᶠ t in 𝓝 s, b < a t := ha.continuousAt (Ioi_mem_nhds hAbove)
      exact (hasDerivAt_const s b).congr_of_eventuallyEq (hNear.mono fun t ht ↦ by
        change max (-b) (min b (a t)) = b
        rw [min_eq_left ht.le, max_eq_right (by linarith)])

/-- For a nonzero constant Gaussian direction the clipping levels occur
on a Haar-null spatial set for almost every real coordinate. -/
theorem ae_scalarClamp_affine_off_kinks (c : UnitTorus → ℝ) (hc : Measurable c)
    {g : ℝ} (hg : g ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ t : ℝ, ∀ᵐ x ∂(volume : Measure UnitTorus), |g * (c x + t)| ≠ b := by
  have hm : MeasurableSet {p : ℝ × UnitTorus | |g * (c p.2 + p.1)| ≠ b} :=
    (measurableSet_eq_fun
      ((measurable_const.mul ((hc.comp measurable_snd).add measurable_fst)).abs)
      measurable_const).compl
  apply (Measure.ae_ae_comm hm).mpr
  refine ae_of_all _ fun x ↦ ?_
  have hAway (x : ℝ) : ∀ᵐ t : ℝ, t ≠ x := by rw [ae_iff]; simp
  filter_upwards [hAway (b / g - c x), hAway (-b / g - c x)] with t h₁ h₂
  intro h
  rcases (abs_eq hb).mp h with h | h
  · apply h₁
    have hs : c x + t = b / g := (eq_div_iff hg).2 (by simpa only [mul_comm] using h)
    linarith
  · apply h₂
    have hs : c x + t = -b / g := (eq_div_iff hg).2 (by simpa only [mul_comm] using h)
    linarith

/-- The manuscript's clamped microscopic potential along a constant
Gaussian translation. -/
def constantGaussianClampedPotential (b strength ε : ℝ) (noise : C(UnitTorus, ℂ))
    (t : ℝ) : C(UnitTorus, ℂ) :=
  clampedPotential b strength ε (noise + ContinuousMap.const UnitTorus (t : ℂ))

theorem constantGaussianClampedPotential_apply (b strength ε : ℝ) (noise : C(UnitTorus, ℂ))
    (t : ℝ) (x : UnitTorus) :
    constantGaussianClampedPotential b strength ε noise t x =
      (max (-b / ε ^ 2) (min (b / ε ^ 2) (coupling strength ε * ((noise x).re + t))) : ℝ) := by
  simp [constantGaussianClampedPotential, clampedPotential]

private theorem scalarClamp_affine_lipschitz (b g c : ℝ) :
    LipschitzWith ⟨|g|, abs_nonneg _⟩ (fun t : ℝ ↦ max (-b) (min b (g * (c + t)))) := by
  have h : LipschitzWith ⟨|g|, abs_nonneg _⟩ (fun t : ℝ ↦ g * (c + t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |g * (c + x) - g * (c + y)| ≤ |g| * |x - y|
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul]
  exact (h.const_min b).const_max (-b)

theorem lipschitzWith_constantGaussianClampedPotential (b strength ε : ℝ)
    (noise : C(UnitTorus, ℂ)) :
    LipschitzWith ⟨|coupling strength ε|, abs_nonneg _⟩
      (constantGaussianClampedPotential b strength ε noise) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg (abs_nonneg _) (dist_nonneg : 0 ≤ dist t s))).mpr
  intro x
  rw [ContinuousMap.sub_apply, constantGaussianClampedPotential_apply,
    constantGaussianClampedPotential_apply, ← Complex.ofReal_sub, Complex.norm_real]
  simpa only [Real.dist_eq, NNReal.coe_mk, show -b / ε ^ 2 = -(b / ε ^ 2) by ring] using
    (scalarClamp_affine_lipschitz (b / ε ^ 2) (coupling strength ε) (noise x).re).dist_le_mul t s

/-- The indicator multiplier left after differentiating the clamp. -/
def constantGaussianClampedSlope (b strength ε : ℝ) (noise : C(UnitTorus, ℂ))
    (s : ℝ) (x : UnitTorus) : ℂ :=
  ((if |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2 then coupling strength ε else 0 : ℝ) : ℂ)

theorem measurable_constantGaussianClampedSlope (b strength ε : ℝ) (noise : C(UnitTorus, ℂ))
    (s : ℝ) : Measurable (constantGaussianClampedSlope b strength ε noise s) := by
  apply Complex.continuous_ofReal.measurable.comp
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_lt ((measurable_const.mul
    ((Complex.continuous_re.measurable.comp noise.continuous.measurable).add measurable_const)).abs)
    measurable_const

theorem norm_constantGaussianClampedSlope_le (b strength ε : ℝ) (noise : C(UnitTorus, ℂ))
    (s : ℝ) (x : UnitTorus) :
    ‖constantGaussianClampedSlope b strength ε noise s x‖ ≤ |coupling strength ε| := by
  simp only [constantGaussianClampedSlope, Complex.norm_real, Real.norm_eq_abs]
  split <;> simp

def constantGaussianClampedSlopeOperator (b strength ε : ℝ) (noise : C(UnitTorus, ℂ))
    (s : ℝ) : UnitTorusOperator :=
  boundedTorusMultiplication
    (measurable_constantGaussianClampedSlope b strength ε noise s).aestronglyMeasurable
    (ae_of_all _ (norm_constantGaussianClampedSlope_le b strength ε noise s))

/-- The derivative of the actual clipped potential along the Gaussian
coordinate exists in Haar L² on every fixed input at almost every
coordinate. Adding the fixed screening and counterterm operator does not
affect the derivative. -/
theorem ae_hasDerivAt_constantGaussianClampedMultiplication
    {b strength ε : ℝ} (hb : 0 ≤ b) (hg : coupling strength ε ≠ 0)
    (noise : C(UnitTorus, ℂ)) (A : UnitTorusOperator) :
    ∀ᵐ s : ℝ, ∀ v : UnitTorusL2,
      HasDerivAt (fun t ↦ (torusMultiplication (constantGaussianClampedPotential b strength ε noise t)
          + A) v) (constantGaussianClampedSlopeOperator b strength ε noise s v) s := by
  let g := coupling strength ε
  let a (t : ℝ) (x : UnitTorus) := constantGaussianClampedPotential b strength ε noise t x
  let U (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t)
  let D (s : ℝ) := constantGaussianClampedSlopeOperator b strength ε noise s
  have hLevels : ∀ᵐ s : ℝ, ∀ᵐ x ∂(volume : Measure UnitTorus), |g * ((noise x).re + s)| ≠ b / ε ^ 2 :=
    ae_scalarClamp_affine_off_kinks (fun x ↦ (noise x).re)
      (Complex.continuous_re.measurable.comp noise.continuous.measurable) hg (by positivity)
  filter_upwards [hLevels] with s hs v
  have hStrong : HasDerivAt (fun t ↦ U t v) (D s v) s := by
    refine hasDerivAt_multiplier_apply_of_ae U (D s) a (K := |g|)
      (constantGaussianClampedSlope b strength ε noise s) s v
      (fun t ↦ torusMultiplication_coe _ v) (boundedTorusMultiplication_coe _ _ v) ?_ ?_ ?_
    · refine hs.mono fun x hx ↦ ?_
      have h := hasDerivAt_scalarClamp_affine (by positivity : 0 ≤ b / ε ^ 2) g (noise x).re s hx
      simpa only [a, constantGaussianClampedPotential_apply, constantGaussianClampedSlope,
        show -b / ε ^ 2 = -(b / ε ^ 2) by ring, g] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht₀ : t ≠ 0 := ht
      refine ae_of_all _ fun x ↦ ?_
      have h := (lipschitzWith_constantGaussianClampedPotential b strength ε noise).dist_le_mul (s + t) s
      have hPoint := (ContinuousMap.norm_coe_le_norm
        (constantGaussianClampedPotential b strength ε noise (s + t) -
          constantGaussianClampedPotential b strength ε noise s) x).trans
          (by simpa only [dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left, NNReal.coe_mk] using h)
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      refine (mul_le_mul_of_nonneg_left hPoint (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr ht₀), mul_one]
    · exact ae_of_all _ (norm_constantGaussianClampedSlope_le b strength ε noise s)
  exact hStrong.add_const (A v)

/-- The derivative quadratic form is the literal spatial integral of the
clipping indicator against the squared propagated test. -/
theorem re_inner_constantGaussianClampedSlopeOperator
    (b strength ε : ℝ) (noise : C(UnitTorus, ℂ)) (s : ℝ) (v : UnitTorusL2) :
    (⟪v, constantGaussianClampedSlopeOperator b strength ε noise s v⟫_ℂ).re =
      ∫ x, (if |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2
        then coupling strength ε else 0) * ‖v x‖ ^ 2 := by
  let D := constantGaussianClampedSlopeOperator b strength ε noise s
  rw [MeasureTheory.L2.inner_def]
  change RCLike.re (∫ x, ⟪v x, D v x⟫_ℂ) = _
  rw [← integral_re (MeasureTheory.L2.integrable_inner v (D v))]
  apply integral_congr_ae
  filter_upwards [boundedTorusMultiplication_coe
    (measurable_constantGaussianClampedSlope b strength ε noise s).aestronglyMeasurable
      (ae_of_all _ (norm_constantGaussianClampedSlope_le b strength ε noise s)) v] with x hx
  let c := if |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2 then coupling strength ε else 0
  change (⟪v x, D v x⟫_ℂ).re = c * ‖v x‖ ^ 2
  change D v x = (c : ℂ) * v x at hx
  rw [hx, RCLike.inner_apply', ← mul_assoc, mul_comm (conj (v x)) (c : ℂ),
    mul_assoc, mul_comm (conj (v x)) (v x), Complex.mul_conj, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- §11.1 response of the effective potential under a Gaussian constant
shift, with the screening decisions fixed. The formula applies wherever
the screened factor is a unit. -/
theorem ae_constantGaussian_effectivePotential_quadratic_derivative
    {m τ b strength ε : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hg : coupling strength ε ≠ 0) (noise : C(UnitTorus, ℂ)) (A : UnitTorusOperator)
    (hSymA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (f : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let U (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A
    ∀ᵐ s : ℝ, IsUnit (1 - U s * K) →
      let v := (1 + K * effectivePotential K (U s) : UnitTorusOperator) f
      HasDerivAt (fun t ↦ (⟪f, effectivePotential K (U t) f⟫_ℂ).re)
        (∫ x, (if |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2
          then coupling strength ε else 0) * ‖v x‖ ^ 2) s := by
  intro K U
  have hU : Continuous U := by
    exact (torusMultiplicationCLM.continuous.comp
      (lipschitzWith_constantGaussianClampedPotential b strength ε noise).continuous).add continuous_const
  have hSym (s : ℝ) (x y : UnitTorusL2) : ⟪U s x, y⟫_ℂ = ⟪x, U s y⟫_ℂ := by
    have hReal (z : UnitTorus) : conj (constantGaussianClampedPotential b strength ε noise s z) =
        constantGaussianClampedPotential b strength ε noise s z := by
      rw [constantGaussianClampedPotential_apply, Complex.conj_ofReal]
    dsimp only [U]
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hSymA,
      ← torusMultiplication_symmetric _ hReal]
  filter_upwards [ae_hasDerivAt_constantGaussianClampedMultiplication hb hg noise A] with s hStrong hUnit
  let v := (1 + K * effectivePotential K (U s) : UnitTorusOperator) f
  let D := constantGaussianClampedSlopeOperator b strength ε noise s
  have h := hasDerivAt_effectivePotential_quadratic_of_strong hm hτ U s hU.continuousAt hUnit
    (hSym s) f (D v) (hStrong v)
  exact h.congr_deriv (re_inner_constantGaussianClampedSlopeOperator b strength ε noise s v)

/-- The marked effective field is the squared propagated test norm. -/
theorem effectiveMarked_quadratic_eq_norm_propagated
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) (U : UnitTorusOperator)
    (hUnit : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hSym : ∀ x y, ⟪U x, y⟫_ℂ = ⟪x, U y⟫_ℂ) (f : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let v := (1 + K * effectivePotential K U : UnitTorusOperator) f
    (⟪f, effectiveMarked K U f⟫_ℂ).re = ‖v‖ ^ 2 := by
  let K := cutoffGreen m τ hm hτ
  let V := effectivePotential K U
  let B := Ring.inverse (1 - U * K)
  let R := screenedInverse m τ hm hτ U
  let v := (1 + K * V : UnitTorusOperator) f
  have hB : B = 1 + U * R := by
    have h := Ring.mul_inverse_cancel _ hUnit
    change (1 - U * K) * B = 1 at h
    rw [sub_mul, one_mul, mul_assoc] at h
    exact eq_add_of_sub_eq h
  have hLeft : 1 + V * K = B := by
    have h := Ring.inverse_mul_cancel _ hUnit
    change B * (1 - U * K) = 1 at h
    rw [mul_sub, mul_one, ← mul_assoc] at h
    change B - V * K = 1 at h
    exact (eq_add_of_sub_eq h).symm
  have hKV : K * V = R * U := (mul_assoc K B U).symm
  have hRv := domainInverse_inner_symmetric (screenedInverse_isDomainInverse hm hτ hUnit)
    (screenedOperator_inner_symmetric hm hτ U hSym)
  have hAdj : ⟪f, B v⟫_ℂ = ⟪v, v⟫_ℂ := by
    change ⟪f, B v⟫_ℂ = ⟪(1 + K * V : UnitTorusOperator) f, v⟫_ℂ
    rw [hB, hKV]
    change ⟪f, v + U (R v)⟫_ℂ = ⟪f + R (U f), v⟫_ℂ
    rw [inner_add_right, inner_add_left, hRv, hSym]
  change (⟪f, (1 + V * K : UnitTorusOperator) v⟫_ℂ).re = _
  rw [hLeft, hAdj]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- Off the truncation event the derivative coincides with the marked
field, multiplied by the coupling. -/
theorem re_inner_constantGaussianClampedSlopeOperator_eq_if_no_clip
    (b strength ε : ℝ) (noise : C(UnitTorus, ℂ)) (s : ℝ) (v : UnitTorusL2)
    (hInterior : ∀ᵐ x ∂(volume : Measure UnitTorus),
      |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2) :
    (⟪v, constantGaussianClampedSlopeOperator b strength ε noise s v⟫_ℂ).re =
      coupling strength ε * ‖v‖ ^ 2 := by
  rw [re_inner_constantGaussianClampedSlopeOperator, ← complexL2_integral_norm_sq,
    ← integral_const_mul]
  exact integral_congr_ae (hInterior.mono fun _ hx ↦ by simp only [if_pos hx])

/-- On the truncation-free event the actual constant-coordinate response
is exactly the marked quadratic form multiplied by the coupling. -/
theorem ae_constantGaussian_effectivePotential_derivative_of_no_clip
    {m τ b strength ε : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hg : coupling strength ε ≠ 0) (noise : C(UnitTorus, ℂ)) (A : UnitTorusOperator)
    (hSymA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) (f : UnitTorusL2) :
    let K := cutoffGreen m τ hm hτ
    let U (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A
    ∀ᵐ s : ℝ, IsUnit (1 - U s * K) →
      constantGaussianClampedPotential b strength ε noise s =
        rawPotential strength ε (noise + ContinuousMap.const UnitTorus (s : ℂ)) →
      HasDerivAt (fun t ↦ (⟪f, effectivePotential K (U t) f⟫_ℂ).re)
        (coupling strength ε * (⟪f, effectiveMarked K (U s) f⟫_ℂ).re) s := by
  intro K U
  let g := coupling strength ε
  have hLevels : ∀ᵐ s : ℝ, ∀ᵐ x ∂(volume : Measure UnitTorus), |g * ((noise x).re + s)| ≠ b / ε ^ 2 :=
    ae_scalarClamp_affine_off_kinks (fun x ↦ (noise x).re)
      (Complex.continuous_re.measurable.comp noise.continuous.measurable) hg (by positivity)
  filter_upwards [hLevels, ae_constantGaussian_effectivePotential_quadratic_derivative hm hτ hb hg
    noise A hSymA f] with s hKinks hDeriv hUnit hNoClip
  let v := (1 + K * effectivePotential K (U s) : UnitTorusOperator) f
  have hLevelsLe (x : UnitTorus) : |g * ((noise x).re + s)| ≤ b / ε ^ 2 := by
    have h := (clampedPotential_eq_iff hb (noise + ContinuousMap.const UnitTorus (s : ℂ))).mp hNoClip x
    simpa only [g, ContinuousMap.add_apply, ContinuousMap.const_apply, Complex.add_re, Complex.ofReal_re] using h
  have hInterior : ∀ᵐ x ∂(volume : Measure UnitTorus), |g * ((noise x).re + s)| < b / ε ^ 2 :=
    hKinks.mono fun x hx ↦ lt_of_le_of_ne (hLevelsLe x) hx
  refine (hDeriv hUnit).congr_deriv ?_
  change (∫ x, (if |g * ((noise x).re + s)| < b / ε ^ 2 then g else 0) * ‖v x‖ ^ 2) =
    g * (⟪f, effectiveMarked K (U s) f⟫_ℂ).re
  rw [← re_inner_constantGaussianClampedSlopeOperator b strength ε noise s v,
    re_inner_constantGaussianClampedSlopeOperator_eq_if_no_clip b strength ε noise s v hInterior,
    effectiveMarked_quadratic_eq_norm_propagated hm hτ (U s) hUnit ?_ f]
  intro x y
  have hReal (z : UnitTorus) : conj (constantGaussianClampedPotential b strength ε noise s z) =
      constantGaussianClampedPotential b strength ε noise s z := by
    rw [constantGaussianClampedPotential_apply, Complex.conj_ofReal]
  dsimp only [U]
  simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hSymA,
    ← torusMultiplication_symmetric _ hReal]

theorem abs_re_inner_constantGaussianClampedSlopeOperator_le
    (b strength ε : ℝ) (noise : C(UnitTorus, ℂ)) (s : ℝ) (v : UnitTorusL2) :
    |(⟪v, constantGaussianClampedSlopeOperator b strength ε noise s v⟫_ℂ).re| ≤
      |coupling strength ε| * ‖v‖ ^ 2 := by
  rw [re_inner_constantGaussianClampedSlopeOperator, ← complexL2_integral_norm_sq,
    ← integral_const_mul, ← Real.norm_eq_abs]
  let f (x : UnitTorus) := (if |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2
    then coupling strength ε else 0) * ‖v x‖ ^ 2
  let G (x : UnitTorus) := |coupling strength ε| * ‖v x‖ ^ 2
  have hGI : Integrable G := by
    exact ((Lp.memLp v).integrable_norm_pow' (p := 2)).const_mul _
  have hMeas : AEStronglyMeasurable f := by
    have h : AEStronglyMeasurable (fun x ↦ (constantGaussianClampedSlope b strength ε noise s x).re)
        (volume : Measure UnitTorus) :=
      (Complex.continuous_re.measurable.comp
        (measurable_constantGaussianClampedSlope b strength ε noise s)).aestronglyMeasurable
    exact h.mul ((Lp.aestronglyMeasurable v).norm.pow 2)
  have hBound (x : UnitTorus) : ‖f x‖ ≤ G x := by
    change ‖((if |coupling strength ε * ((noise x).re + s)| < b / ε ^ 2
      then coupling strength ε else 0) * ‖v x‖ ^ 2)‖ ≤ _
    split
    · simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v x‖), G, le_refl]
    · simp only [zero_mul, norm_zero]
      dsimp only [G]
      positivity
  have hFI : Integrable f := hGI.mono' hMeas (ae_of_all _ hBound)
  exact (norm_integral_le_integral_norm f).trans (integral_mono hFI.norm hGI hBound)

/-- A zero activation weight has zero derivative at every differentiable
point. Multiplying by an observable bounded on the positive support keeps
this zero derivative even if the observable is undefined by its resolvent
formula off that support. -/
theorem hasDerivAt_weighted_observation_of_nonneg {w F : ℝ → ℝ} {w' F' s : ℝ}
    (hw : HasDerivAt w w' s) (hW : ∀ t, 0 ≤ w t)
    {B : ℝ} (hB : ∀ t, w t ≠ 0 → ‖F t‖ ≤ B)
    (hF : w s ≠ 0 → HasDerivAt F F' s) :
    HasDerivAt (fun t ↦ w t * F t) (w s * F' + w' * F s) s := by
  by_cases hs : w s = 0
  · have hMin : IsLocalMin w s := Eventually.of_forall fun t ↦ by rw [hs]; exact hW t
    have hW' := hMin.hasDerivAt_eq_zero hw
    rw [hs, hW', zero_mul, zero_mul, zero_add, hasDerivAt_iff_tendsto_slope_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hSlope : Tendsto (fun u : ℝ ↦ u⁻¹ * w (s + u)) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [smul_eq_mul, hs, sub_zero, hW'] using hw.tendsto_slope_zero
    have h := hSlope.norm.mul_const B
    simp only [norm_zero, zero_mul] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
    exact Eventually.of_forall fun u ↦ by
      rw [hs, zero_mul, sub_zero, smul_eq_mul, ← mul_assoc, norm_mul]
      by_cases hu : w (s + u) = 0
      · simp [hu]
      · exact mul_le_mul_of_nonneg_left (hB _ hu) (norm_nonneg _)
  · simpa only [add_comm] using hw.mul (hF hs)

/-- The observable only needs a Lipschitz bound between points carrying
positive weight. Its weighted product is globally Lipschitz. -/
theorem lipschitzWith_weighted_observation_of_support {w F : ℝ → ℝ} {Kw KF B M : ℝ≥0}
    (hw : LipschitzWith Kw w) (hW : ∀ t, ‖w t‖ ≤ M)
    (hF : LipschitzOnWith KF F {t | w t ≠ 0}) (hB : ∀ t, w t ≠ 0 → ‖F t‖ ≤ B) :
    LipschitzWith (Kw * B + M * KF) (fun t ↦ w t * F t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hBase : 0 ≤ (M : ℝ) * KF * dist x y := by positivity
  change ‖w x * F x - w y * F y‖ ≤ ((Kw : ℝ) * B + (M : ℝ) * KF) * dist x y
  by_cases hx : w x = 0
  · by_cases hy : w y = 0
    · simp only [hx, hy, zero_mul, sub_self, norm_zero]
      positivity
    · have hWdiff := hw.dist_le_mul y x
      rw [dist_eq_norm, hx, sub_zero, dist_comm y x] at hWdiff
      rw [hx, zero_mul, zero_sub, norm_neg, norm_mul, add_mul, mul_right_comm (Kw : ℝ)]
      exact (mul_le_mul hWdiff (hB y hy) (norm_nonneg _) (by positivity)).trans (le_add_of_nonneg_right hBase)
  · by_cases hy : w y = 0
    · have hWdiff := hw.dist_le_mul x y
      rw [dist_eq_norm, hy, sub_zero] at hWdiff
      rw [hy, zero_mul, sub_zero, norm_mul, add_mul, mul_right_comm (Kw : ℝ)]
      exact (mul_le_mul hWdiff (hB x hx) (norm_nonneg _) (by positivity)).trans (le_add_of_nonneg_right hBase)
    · have hwxy := hw.dist_le_mul x y
      have hFxy := hF.dist_le_mul x hx y hy
      rw [dist_eq_norm] at hwxy hFxy
      rw [show w x * F x - w y * F y =
        (w x - w y) * F x + w y * (F x - F y) by ring]
      calc
        _ ≤ ‖w x - w y‖ * ‖F x‖ + ‖w y‖ * ‖F x - F y‖ := by
          simpa only [norm_mul] using norm_add_le ((w x - w y) * F x) (w y * (F x - F y))
        _ ≤ ((Kw : ℝ) * dist x y) * B + (M : ℝ) * ((KF : ℝ) * dist x y) :=
          add_le_add (mul_le_mul hwxy (hB x hx) (norm_nonneg _) (by positivity))
            (mul_le_mul (hW y) hFxy (norm_nonneg _) (NNReal.coe_nonneg _))
        _ = _ := by ring

/-- The unit-normalized constant mode is an eigenvector of the cutoff
Green operator with its scalar zero-frequency multiplier. -/
theorem cutoffGreen_apply_constant_mode {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ) :
    cutoffGreen m τ hm hτ (torusOperatorMode 1 (0 : Grid 4)) =
      (cutoffGreenSymbol τ m : ℂ) • torusOperatorMode 1 (0 : Grid 4) := by
  let e := (torusOperatorFourierBasis 1).repr
  let f := torusOperatorMode 1 (0 : Grid 4)
  have hF (k : Grid 4) : e f k = if k = 0 then 1 else 0 := by
    change (torusOperatorFourierBasis 1).repr (torusOperatorMode 1 (0 : Grid 4)) k = _
    rw [← torusOperatorFourierBasis_apply, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  apply e.injective
  ext k
  have hK := cutoffGreen_repr hm hτ f k
  change e (cutoffGreen m τ hm hτ f) k = _ at hK
  change e (cutoffGreen m τ hm hτ f) k = e ((cutoffGreenSymbol τ m : ℂ) • f) k
  rw [hK, map_smul, lp.coeFn_smul, Pi.smul_apply, hF]
  by_cases hk : k = 0
  · subst k
    rw [show massiveFrequency m (0 : Grid 4) = m by simp [massiveFrequency, periodicFrequency, squareSum]]
    simp
  · simp [hk]

theorem cutoffGreenSymbol_terminal_lower {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτm : τ * m ≤ 1) : τ / 2 ≤ cutoffGreenSymbol τ m := by
  let x := τ * m
  have hx : 0 ≤ x := mul_nonneg hτ.le hm.le
  have h₁ : 0 < 1 + x := by linarith
  have hexp : 1 + x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]
  have hBound := inv_anti₀ h₁ hexp
  rw [← Real.exp_neg] at hBound
  have hHalf : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have hProd := mul_le_mul_of_nonneg_left hτm hx
    change x * x ≤ x * 1 at hProd
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp]
    apply (le_div_iff₀ h₁).mpr
    nlinarith only [hProd]
  rw [cutoffGreenSymbol, le_div_iff₀ hm, freeHeatSymbol]
  rw [neg_mul]
  change τ / 2 * m ≤ 1 - Real.exp (-x)
  rw [show τ / 2 * m = x / 2 by dsimp only [x]; ring]
  linarith only [hHalf, hBound]

/-- The propagated constant test has uniform norm under the screened
inverse bound. This is the size estimate used for the marked response. -/
theorem norm_terminal_propagated_constant_le {m τ D : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτm : τ * m ≤ 1) {U : UnitTorusOperator}
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hR : ‖screenedInverse m τ hm hτ U‖ ≤ D * τ) :
    let K := cutoffGreen m τ hm hτ
    ‖(1 + K * effectivePotential K U : UnitTorusOperator)
      (torusOperatorMode 1 (0 : Grid 4))‖ ≤ 2 * D := by
  let K := cutoffGreen m τ hm hτ
  let V := effectivePotential K U
  let R := screenedInverse m τ hm hτ U
  let f := torusOperatorMode 1 (0 : Grid 4)
  let k := cutoffGreenSymbol τ m
  let v := (1 + K * V : UnitTorusOperator) f
  have hf : ‖f‖ = 1 := by
    rw [show f = (torusOperatorFourierBasis 1) 0 from (torusOperatorFourierBasis_apply ..).symm]
    exact (torusOperatorFourierBasis 1).orthonormal.norm_eq_one 0
  have hKf : K f = (k : ℂ) • f := cutoffGreen_apply_constant_mode hm hτ
  have hRf : R f = (k : ℂ) • v := by
    rw [show R = K + K * V * K from screenedInverse_eq_cutoff_add_effective hm hτ hU]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, hKf, map_smul, v,
      ContinuousLinearMap.one_apply, smul_add]
  have hNorm : k * ‖v‖ ≤ D * τ := by
    have h := (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg f))
    rw [hRf, norm_smul, hf, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (cutoffGreenSymbol_pos hτ hm).le] at h
    exact h
  have hLo := cutoffGreenSymbol_terminal_lower hm hτ hτm
  have h := (mul_le_mul_of_nonneg_right hLo (norm_nonneg v)).trans hNorm
  change ‖v‖ ≤ 2 * D
  apply (mul_le_mul_left hτ).mp
  linarith only [h]

/-- The literal constant effective observation is controlled by the
scaled screened inverse, uniformly in the initial clipped operator norm. -/
theorem abs_effectivePotential_constant_mode_le {m τ D : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (hτm : τ * m ≤ 1) {U : UnitTorusOperator}
    (hU : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hR : ‖screenedInverse m τ hm hτ U‖ ≤ D * τ) :
    let K := cutoffGreen m τ hm hτ
    let f := torusOperatorMode 1 (0 : Grid 4)
    |(⟪f, effectivePotential K U f⟫_ℂ).re| ≤ 2 * (2 * D + 1) / τ := by
  intro K f
  let V := effectivePotential K U
  let v := (1 + K * V : UnitTorusOperator) f
  let k := cutoffGreenSymbol τ m
  have hf : ‖f‖ = 1 := by
    rw [show f = (torusOperatorFourierBasis 1) 0 from (torusOperatorFourierBasis_apply ..).symm]
    exact (torusOperatorFourierBasis 1).orthonormal.norm_eq_one 0
  have hKf : K f = (k : ℂ) • f := cutoffGreen_apply_constant_mode hm hτ
  have hKV : K (V f) = v - f := by
    simp only [v, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply,
      add_sub_cancel_left]
  have hPair : k * (⟪f, V f⟫_ℂ).re = (⟪f, v - f⟫_ℂ).re := by
    rw [← hKV, ← cutoffGreen_inner_symmetric hm hτ, hKf, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hV : ‖v‖ ≤ 2 * D := norm_terminal_propagated_constant_le hm hτ hτm hU hR
  have hk : 0 ≤ k := (cutoffGreenSymbol_pos hτ hm).le
  have hL : k * |(⟪f, V f⟫_ℂ).re| ≤ 2 * D + 1 := by
    rw [← abs_of_nonneg hk, ← abs_mul, hPair]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
      rw [hf, one_mul]
      exact (norm_sub_le v f).trans (by rw [hf]; gcongr)))
  have hBound := (mul_le_mul_of_nonneg_right (cutoffGreenSymbol_terminal_lower hm hτ hτm)
    (abs_nonneg (⟪f, V f⟫_ℂ).re)).trans hL
  apply (le_div_iff₀ hτ).mpr
  change |(⟪f, V f⟫_ℂ).re| * τ ≤ _
  linarith only [hBound]

open scoped Classical in
/-- The clipped response differs from the marked response only on the
physical truncation event, with a uniform bound on the constant test. -/
theorem ae_terminal_constant_response_clip_error_le
    {m τ b strength ε D : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hτm : τ * m ≤ 1) (hb : 0 ≤ b)
    (hg : coupling strength ε ≠ 0) (noise : C(UnitTorus, ℂ)) (A : UnitTorusOperator)
    (hSymA : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) :
    let K := cutoffGreen m τ hm hτ
    let f := torusOperatorMode 1 (0 : Grid 4)
    let U (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A
    let v (t : ℝ) := (1 + K * effectivePotential K (U t) : UnitTorusOperator) f
    let clipped (t : ℝ) := constantGaussianClampedPotential b strength ε noise t ≠
      rawPotential strength ε (noise + ContinuousMap.const UnitTorus (t : ℂ))
    ∀ᵐ t : ℝ, IsUnit (1 - U t * K) → ‖screenedInverse m τ hm hτ (U t)‖ ≤ D * τ →
      |(⟪v t, constantGaussianClampedSlopeOperator b strength ε noise t (v t)⟫_ℂ).re -
        coupling strength ε * (⟪f, effectiveMarked K (U t) f⟫_ℂ).re| ≤
      (8 * D ^ 2 * |coupling strength ε|) * if clipped t then 1 else 0 := by
  intro K f U v clipped
  let g := coupling strength ε
  have hLevels : ∀ᵐ t : ℝ, ∀ᵐ x ∂(volume : Measure UnitTorus), |g * ((noise x).re + t)| ≠ b / ε ^ 2 :=
    ae_scalarClamp_affine_off_kinks (fun x ↦ (noise x).re)
      (Complex.continuous_re.measurable.comp noise.continuous.measurable) hg (by positivity)
  filter_upwards [hLevels] with t ht hUnit hR
  have hSym (x y : UnitTorusL2) : ⟪U t x, y⟫_ℂ = ⟪x, U t y⟫_ℂ := by
    have hReal (z : UnitTorus) : conj (constantGaussianClampedPotential b strength ε noise t z) =
        constantGaussianClampedPotential b strength ε noise t z := by
      rw [constantGaussianClampedPotential_apply, Complex.conj_ofReal]
    dsimp only [U]
    simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hSymA,
      ← torusMultiplication_symmetric _ hReal]
  have hJ : (⟪f, effectiveMarked K (U t) f⟫_ℂ).re = ‖v t‖ ^ 2 :=
    effectiveMarked_quadratic_eq_norm_propagated hm hτ (U t) hUnit hSym f
  rw [hJ]
  by_cases h : clipped t
  · rw [if_pos h, mul_one]
    have hV : ‖v t‖ ≤ 2 * D := norm_terminal_propagated_constant_le hm hτ hτm hUnit hR
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v t‖)]
    calc
      _ ≤ |g| * ‖v t‖ ^ 2 + |g| * ‖v t‖ ^ 2 := add_le_add_right
        (abs_re_inner_constantGaussianClampedSlopeOperator_le b strength ε noise t (v t)) _
      _ = (2 * |g|) * ‖v t‖ ^ 2 := by ring
      _ ≤ (2 * |g|) * (2 * D) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hV 2) (by positivity)
      _ = _ := by dsimp only [g]; ring
  · rw [if_neg h, mul_zero]
    have hEq : constantGaussianClampedPotential b strength ε noise t =
        rawPotential strength ε (noise + ContinuousMap.const UnitTorus (t : ℂ)) :=
      not_not.mp h
    have hLe (x : UnitTorus) : |g * ((noise x).re + t)| ≤ b / ε ^ 2 := by
      have h := (clampedPotential_eq_iff hb (noise + ContinuousMap.const UnitTorus (t : ℂ))).mp hEq x
      simpa only [g, ContinuousMap.add_apply, ContinuousMap.const_apply, Complex.add_re, Complex.ofReal_re] using h
    have hInterior : ∀ᵐ x ∂(volume : Measure UnitTorus), |g * ((noise x).re + t)| < b / ε ^ 2 :=
      ht.mono fun x hx ↦ lt_of_le_of_ne (hLe x) hx
    rw [re_inner_constantGaussianClampedSlopeOperator_eq_if_no_clip b strength ε noise t (v t) hInterior,
      sub_self, abs_zero]

/-- The scale-budget margin makes the normalized activation derivative
contribution in the constant-mode response tend to zero. -/
theorem tendsto_terminalResponse_probabilityDerivative_scale_sum
    {J : Type*} (s : ℝ → Finset J) (radius exponent : ℝ → J → ℝ)
    {c γ B : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    (hCount : ∀ᶠ ε in cutoffFilter, (s ε).card ≤ B * logCutoff ε)
    (hBudget : ∀ᶠ ε in cutoffFilter, ∀ j ∈ s ε, 0 < radius ε j ∧
      2 * (1 - scaleFraction ε c (radius ε j)) + γ ≤ exponent ε j) :
    Tendsto (fun ε ↦ (finalRadius (logCutoff ε))⁻¹ ^ 2 * (logCutoff ε) ^ 2 *
      ∑ j ∈ s ε, (radius ε j)⁻¹ ^ 2 * Real.exp (-(exponent ε j) * logCutoff ε))
      cutoffFilter (𝓝 0) := by
  have hL : Tendsto logCutoff cutoffFilter atTop := by
    have h : Tendsto (fun ε : ℝ ↦ -Real.log ε) cutoffFilter atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h.congr fun ε ↦ by simp only [logCutoff, one_div, Real.log_inv]
  have hExp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (25 / 8) γ hγ).comp hL
  have hLim : Tendsto (fun ε ↦ B * c⁻¹ ^ 2 *
      ((logCutoff ε) ^ (25 / 8 : ℝ) * Real.exp (-γ * logCutoff ε))) cutoffFilter (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hExp.const_mul (B * c⁻¹ ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hLim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    hCount, hBudget] with ε hε hε₁ hiCount hiBudget
  have hεPos : 0 < ε := hε
  let L := logCutoff ε
  have hL₀ : 0 < L := logCutoff_pos hεPos hε₁
  have hS : (∑ j ∈ s ε, (radius ε j)⁻¹ ^ 2 * Real.exp (-(exponent ε j) * L)) ≤
      (B * L) * (c⁻¹ ^ 2 * Real.exp (-γ * L)) := by
    calc
      _ ≤ ∑ _j ∈ s ε, c⁻¹ ^ 2 * Real.exp (-γ * L) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hr, hBud⟩ := hiBudget j hj
        exact scale_exponential_cost (k := 2) hεPos hε₁ hc hr (by exact_mod_cast hBud)
      _ = (s ε).card * (c⁻¹ ^ 2 * Real.exp (-γ * L)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hiCount (by positivity)
  change (finalRadius L)⁻¹ ^ 2 * L ^ 2 * _ ≤ B * c⁻¹ ^ 2 *
    (L ^ (25 / 8 : ℝ) * Real.exp (-γ * L))
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
  have hRadius : (finalRadius L)⁻¹ ^ 2 = L ^ (1 / 8 : ℝ) := by
    rw [finalRadius, ← Real.rpow_neg hL₀.le, ← Real.rpow_mul_natCast hL₀.le]
    norm_num
  rw [hRadius]
  have hPowers : L ^ (1 / 8 : ℝ) * L ^ 2 * L = L ^ (25 / 8 : ℝ) := calc
    _ = L ^ (1 / 8 : ℝ) * L ^ (2 : ℝ) * L ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      norm_num
    _ = _ := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
      congr 1
      norm_num
  linear_combination B * c⁻¹ ^ 2 * Real.exp (-γ * L) * hPowers

/-- Normalize the genuine mixed constant-mode moment after Gaussian
integration by parts, using the computed scalar response limit. -/
theorem tendsto_terminal_constantMixedCovariance
    {strength : ℝ} (hstrength : 0 < strength) (hcrit : strength < lambdaCritical)
    {moment j clipError activationError : ℝ → ℝ}
    (hIdentity : ∀ᶠ ε in cutoffFilter,
      moment ε = coupling strength ε * j ε + clipError ε + activationError ε)
    (hResponse : Tendsto j cutoffFilter (𝓝 (responseFlow strength 1)))
    (hClip : Tendsto (fun ε ↦ (coupling strength ε)⁻¹ * clipError ε) cutoffFilter (𝓝 0))
    (hActivation : Tendsto (fun ε ↦ (coupling strength ε)⁻¹ * activationError ε) cutoffFilter (𝓝 0)) :
    Tendsto (fun ε ↦ (coupling strength ε * moment ε) / (coupling strength ε) ^ 2)
      cutoffFilter (𝓝 (beta strength)⁻¹) := by
  have h := (hResponse.add hClip).add hActivation
  rw [responseFlow_terminal hstrength hcrit, add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hIdentity, coupling_eventually_pos_real_cutoff hstrength] with ε hε hg
  rw [hε]
  field_simp [hg.ne']
  ring

private theorem bddBelow_terminal_rayleigh_values {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U : UnitTorusOperator) (G : Set UnitTorus) :
    BddBelow (Set.range fun p : unitTorusRayleighTest G ↦ τ * graphScreenedEnergy m τ hm hτ U p.1) := by
  let V := freeCorrection m τ hm hτ - U
  refine ⟨-(τ * ‖V‖), ?_⟩
  rintro _ ⟨p, rfl⟩
  have hp : ‖p.1.1‖ = 1 := p.2.2
  have hFree : 0 ≤ graphFreeEnergy m p.1 :=
    add_nonneg (mul_nonneg hm.le (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hI : |(⟪p.1.1, V p.1.1⟫_ℂ).re| ≤ ‖V‖ := by
    have h := (Complex.abs_re_le_norm ⟪p.1.1,V p.1.1⟫_ℂ).trans
      ((norm_inner_le_norm p.1.1 (V p.1.1)).trans
        (mul_le_mul_of_nonneg_left (V.le_opNorm p.1.1) (norm_nonneg p.1.1)))
    simpa only [hp, one_mul, mul_one] using h
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left
    ((abs_le.mp hI).1.trans (le_add_of_nonneg_left hFree)) hτ.le

/-- Perturbing the screened potential changes its normalized Rayleigh
infimum by at most the scale time times the operator norm difference. -/
theorem abs_unitTorusLocalEnergy_sub_le {m τ : ℝ} (hm : 0 < m) (hτ : 0 < τ)
    (U U' : UnitTorusOperator) (G : Set UnitTorus) [Nonempty (unitTorusRayleighTest G)] :
    |unitTorusLocalEnergy m τ hm hτ U G - unitTorusLocalEnergy m τ hm hτ U' G| ≤ τ * ‖U - U'‖ := by
  let F (A : UnitTorusOperator) (p : unitTorusRayleighTest G) :=
    τ * graphScreenedEnergy m τ hm hτ A p.1
  have hMono (A A' : UnitTorusOperator) : (⨅ p, F A p) - τ * ‖A - A'‖ ≤ ⨅ p, F A' p := by
    refine le_ciInf fun p ↦ ?_
    have hp : ‖p.1.1‖ = 1 := p.2.2
    have hV : |(⟪p.1.1, (A - A') p.1.1⟫_ℂ).re| ≤ ‖A - A'‖ := by
      have h := (Complex.abs_re_le_norm ⟪p.1.1,(A - A') p.1.1⟫_ℂ).trans
        ((norm_inner_le_norm p.1.1 ((A - A') p.1.1)).trans
          (mul_le_mul_of_nonneg_left ((A - A').le_opNorm p.1.1) (norm_nonneg p.1.1)))
      simpa only [hp, one_mul, mul_one] using h
    have hPoint : F A p - F A' p = -τ * (⟪p.1.1, (A - A') p.1.1⟫_ℂ).re := by
      simp only [F, graphScreenedEnergy, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      ring
    have hLe : F A p ≤ F A' p + τ * ‖A - A'‖ := by
      have hh := mul_le_mul_of_nonneg_left (abs_le.mp hV).1 hτ.le
      linarith only [hPoint, hh]
    exact sub_le_iff_le_add.mpr
      ((ciInf_le (bddBelow_terminal_rayleigh_values hm hτ A G) p).trans hLe)
  have h1 := hMono U U'
  have h2 := hMono U' U
  rw [norm_sub_rev] at h2
  change |(⨅ p, F U p) - (⨅ p, F U' p)| ≤ _
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

/-- For a fixed branch the untranslated screening increment is constant,
so the local Rayleigh energy is Lipschitz with constant `τ |g|`. -/
theorem lipschitzWith_constantGaussianLocalEnergy {m τ b strength ε : ℝ}
    (hm : 0 < m) (hτ : 0 < τ) (noise : C(UnitTorus, ℂ)) (A : UnitTorusOperator)
    (G : Set UnitTorus) [Nonempty (unitTorusRayleighTest G)] :
    let U (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A
    LipschitzWith ⟨τ * |coupling strength ε|, by positivity⟩
      (fun t ↦ unitTorusLocalEnergy m τ hm hτ (U t) G) := by
  intro U
  apply LipschitzWith.of_dist_le_mul
  intro t s
  have hOp : ‖U t - U s‖ ≤ |coupling strength ε| * dist t s := by
    change ‖torusMultiplicationCLM (constantGaussianClampedPotential b strength ε noise t) + A -
      (torusMultiplicationCLM (constantGaussianClampedPotential b strength ε noise s) + A)‖ ≤ _
    rw [add_sub_add_right_eq_sub, ← map_sub, torusMultiplicationCLM_apply]
    exact (torusMultiplication_norm_le _).trans
      (by simpa only [dist_eq_norm, NNReal.coe_mk] using
        (lipschitzWith_constantGaussianClampedPotential b strength ε noise).dist_le_mul t s)
  rw [Real.dist_eq, NNReal.coe_mk, mul_assoc]
  exact (abs_unitTorusLocalEnergy_sub_le hm hτ (U t) (U s) G).trans
    (mul_le_mul_of_nonneg_left hOp hτ.le)

private theorem activationProfile_global_derivative_bound :
    ∃ B ≥ 0, ∀ z : ℝ, |deriv activationProfile z| ≤ B := by
  have hC : Continuous (deriv activationProfile) :=
    (activationProfile_contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hC.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun z ↦ ?_⟩
  by_cases hz : z ∈ Set.Ioo 0 1
  · have hAbs : |deriv activationProfile z| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB z ⟨hz.1.le, hz.2.le⟩
    exact hAbs.trans (le_max_right _ _)
  · simp only [activationProfile_deriv_zero_of_not_mem hz, abs_zero, le_max_left]

/-- The derivative of the activation probability vanishes outside the
rare event and costs the Lipschitz constant of the tested energy inside. -/
theorem ae_deriv_activationProbability_comp_lipschitz {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ 0, ∀ (e : ℝ → ℝ) {K : ℝ≥0}, LipschitzWith K e →
      ∀ᵐ t : ℝ, |deriv (fun z ↦ activationProbability δ (e z)) t| ≤
        C * (K : ℝ) * if e t < 5 * δ then 1 else 0 := by
  obtain ⟨B, hB, hDerivB⟩ := activationProfile_global_derivative_bound
  refine ⟨B / δ, div_nonneg hB hδ.le, fun e K hLip ↦ ?_⟩
  filter_upwards [hLip.ae_differentiableAt_real] with t ht
  let z := (e t - 4 * δ) / δ
  have hA := ((activationProfile_contDiff (n := 1)).differentiable (by simp) z).hasDerivAt
  have hZ := (ht.hasDerivAt.sub (hasDerivAt_const t (4 * δ))).div_const δ
  have hP : HasDerivAt (fun x ↦ activationProbability δ (e x))
      (deriv activationProfile z * (deriv e t / δ)) t := by
    simpa only [activationProbability, sub_zero, z] using hA.comp t hZ
  rw [hP.deriv]
  by_cases hRare : e t < 5 * δ
  · rw [if_pos hRare, mul_one, abs_mul, abs_div, abs_of_pos hδ]
    have hE : |deriv e t| ≤ (K : ℝ) := by
      simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := t) hLip)
    exact (mul_le_mul (hDerivB z) (div_le_div_of_nonneg_right hE hδ.le) (abs_nonneg _ |> fun h ↦
      div_nonneg h hδ.le) hB).trans_eq (by ring)
  · rw [if_neg hRare, mul_zero, activationProfile_deriv_zero_of_not_mem, zero_mul, abs_zero]
    intro hz
    have hz' : z < 1 := hz.2
    change (e t - 4 * δ) / δ < 1 at hz'
    have hz'' := (div_lt_iff₀ hδ).mp hz'
    exact hRare (by linarith)

private theorem abs_quadraticPairing_le_opNorm (T : UnitTorusOperator) (f : UnitTorusL2) :
    |(⟪f, T f⟫_ℂ).re| ≤ ‖T‖ * ‖f‖ ^ 2 := by
  have h := (Complex.abs_re_le_norm ⟪f,T f⟫_ℂ).trans ((norm_inner_le_norm f (T f)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm f) (norm_nonneg f)))
  exact h.trans_eq (by ring)

/-- Operator control on a branch support gives a Lipschitz bound for its
effective quadratic form without extending the inverse through poles. -/
theorem lipschitzOnWith_effectivePotential_quadratic_of_unit_bounds
    (K : UnitTorusOperator) (U : ℝ → UnitTorusOperator) (f : UnitTorusL2) (S : Set ℝ)
    {L B C : ℝ≥0} (hU : LipschitzWith L U)
    (hUnit : ∀ t ∈ S, IsUnit (1 - U t * K)) (hB : ∀ t ∈ S, ‖U t‖ ≤ B)
    (hC : ∀ t ∈ S, ‖Ring.inverse (1 - U t * K)‖ ≤ C) :
    LipschitzOnWith (C * L * (1 + ‖K‖₊ * (C * B)) * ‖f‖₊ ^ 2)
      (fun t ↦ (⟪f, effectivePotential K (U t) f⟫_ℂ).re) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  let V (t : ℝ) := effectivePotential K (U t)
  let A (t : ℝ) := Ring.inverse (1 - U t * K)
  have hV : ‖V s‖ ≤ (C : ℝ) * B := (norm_mul_le _ _).trans
    (mul_le_mul (hC s hs) (hB s hs) (norm_nonneg _) (NNReal.coe_nonneg _))
  have hKS : ‖1 + K * V s‖ ≤ 1 + ‖K‖ * ((C : ℝ) * B) := by
    have hOne : ‖(1 : UnitTorusOperator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact (norm_add_le _ _).trans (add_le_add hOne
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hV (norm_nonneg _))))
  have hD : ‖U t - U s‖ ≤ (L : ℝ) * dist t s := by
    simpa only [dist_eq_norm] using hU.dist_le_mul t s
  have hVS : ‖V t - V s‖ ≤ (C : ℝ) * (L * dist t s) * (1 + ‖K‖ * ((C : ℝ) * B)) := by
    rw [show V t - V s = A t * (U t - U s) * (1 + K * V s) from
      effectivePotential_sub_of_perturbations K (U s) (U t) (hUnit s hs) (hUnit t ht)]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (hC t ht) hD (norm_nonneg _) (NNReal.coe_nonneg _)))
      hKS (norm_nonneg _) (by positivity))
  rw [Real.dist_eq]
  change |(⟪f, V t f⟫_ℂ).re - (⟪f, V s f⟫_ℂ).re| ≤ _
  rw [← Complex.sub_re, ← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  refine (abs_quadraticPairing_le_opNorm (V t - V s) f).trans
    ((mul_le_mul_of_nonneg_right hVS (sq_nonneg _)).trans_eq ?_)
  push_cast
  ring

/-- The conditional finite-branch Gaussian integration-by-parts identity
requires observable Lipschitz control only on the support of its branch.
Derivative integrability follows from the same bounds. -/
theorem gaussianReal_integral_mul_supported_choices {J : Type*} (s : Finset J)
    (w F : J → ℝ → ℝ) (Kw KF B : J → ℝ≥0)
    (hw : ∀ j ∈ s, LipschitzWith (Kw j) (w j))
    (hW : ∀ j ∈ s, ∀ t, 0 ≤ w j t ∧ w j t ≤ 1)
    (hF : ∀ j ∈ s, LipschitzOnWith (KF j) (F j) {t | w j t ≠ 0})
    (hFB : ∀ j ∈ s, ∀ t, w j t ≠ 0 → ‖F j t‖ ≤ B j)
    (hFM : ∀ j ∈ s, Measurable (F j)) :
    (∫ t, t * ∑ j ∈ s, w j t * F j t ∂ProbabilityTheory.gaussianReal 0 1) =
      (∫ t, ∑ j ∈ s, w j t * deriv (F j) t ∂ProbabilityTheory.gaussianReal 0 1) +
        ∫ t, ∑ j ∈ s, deriv (w j) t * F j t ∂ProbabilityTheory.gaussianReal 0 1 := by
  have hOpen (j : J) (hj : j ∈ s) : IsOpen {t | w j t ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage (hw j hj).continuous
  have hWL (j : J) (hj : j ∈ s) : ∀ t, ‖w j t‖ ≤ (1 : ℝ≥0) :=
    fun t ↦ by
      rw [Real.norm_of_nonneg (hW j hj t).1]
      exact (hW j hj t).2
  have hP (j : J) (hj : j ∈ s) : LipschitzWith (Kw j * B j + 1 * KF j) (fun t ↦ w j t * F j t) :=
    lipschitzWith_weighted_observation_of_support (hw j hj) (hWL j hj) (hF j hj) (hFB j hj)
  have hPB (j : J) (hj : j ∈ s) (t : ℝ) : ‖w j t * F j t‖ ≤ B j := by
    by_cases h : w j t = 0
    · simp [h, NNReal.coe_nonneg]
    · rw [norm_mul]
      exact (mul_le_mul (hWL j hj t) (hFB j hj t h) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hA (j : J) (hj : j ∈ s) : ∀ᵐ t : ℝ, w j t ≠ 0 → DifferentiableAt ℝ (F j) t := by
    have hs := (hOpen j hj).measurableSet
    have h := (hF j hj).ae_differentiableWithinAt_real hs
    have h' := (ae_restrict_iff' hs).mp h
    exact h'.mono fun t ht hwt ↦
      (ht hwt).differentiableAt ((hOpen j hj).mem_nhds hwt)
  have hZ (j : J) (hj : j ∈ s) {t : ℝ} (ht : w j t = 0) : deriv (w j) t = 0 := by
    by_cases hD : DifferentiableAt ℝ (w j) t
    · have hMin : IsLocalMin (w j) t := Eventually.of_forall fun x ↦ by
        rw [ht]
        exact (hW j hj x).1
      exact hMin.hasDerivAt_eq_zero hD.hasDerivAt
    · exact deriv_zero_of_not_differentiableAt hD
  have hI₁ (j : J) (hj : j ∈ s) :
      Integrable (fun t ↦ w j t * deriv (F j) t) (ProbabilityTheory.gaussianReal 0 1) := by
    refine (integrable_const (KF j : ℝ)).mono'
      (((hw j hj).continuous.measurable.mul (measurable_deriv _)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun t ↦ by
      by_cases ht : w j t = 0
      · simp [ht, NNReal.coe_nonneg]
      · rw [norm_mul]
        exact (mul_le_mul (hWL j hj t)
          (norm_deriv_le_of_lipschitzOn ((hOpen j hj).mem_nhds ht) (hF j hj))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hI₂ (j : J) (hj : j ∈ s) :
      Integrable (fun t ↦ deriv (w j) t * F j t) (ProbabilityTheory.gaussianReal 0 1) := by
    refine (integrable_const ((Kw j : ℝ) * B j)).mono'
      (((measurable_deriv _).mul (hFM j hj)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun t ↦ by
      by_cases ht : w j t = 0
      · simp only [hZ j hj ht, zero_mul, norm_zero]
        positivity
      · rw [norm_mul]
        exact mul_le_mul (norm_deriv_le_of_lipschitz (hw j hj)) (hFB j hj t ht)
          (norm_nonneg _) (NNReal.coe_nonneg _)
  refine gaussianReal_integral_mul_finset_weighted_choices s w
    (fun j ↦ deriv (w j)) F (fun j ↦ deriv (F j))
    (fun j hj ↦ (hP j hj).continuous) ?_ (fun j ↦ B j) hPB ?_ hI₁ hI₂
  · intro j hj
    filter_upwards [(hw j hj).ae_differentiableAt_real, hA j hj] with t hw' hF'
    exact hasDerivAt_weighted_observation_of_nonneg hw'.hasDerivAt
      (fun x ↦ (hW j hj x).1) (hFB j hj) (fun ht ↦ (hF' ht).hasDerivAt)
  · intro j hj a b
    let M : ℝ≥0 := ⟨(Real.sqrt (2 * Real.pi))⁻¹, by positivity⟩
    refine ⟨M * B j + M * (Kw j * B j + 1 * KF j), ?_⟩
    exact (lipschitzWith_weighted_observation_of_support (M := M) lipschitzWith_standardGaussian_density
      norm_standardGaussian_density_le_normalizer (hP j hj).lipschitzOnWith
      (fun t _ ↦ hPB j hj t)).lipschitzOnWith

/-- Conditional §11.1 response, with the actual clipped potential in each
fixed decision branch. The support bounds are stated for the potential and
its screened inverse factor, from which the observable bounds follow. -/
theorem gaussianReal_integral_mul_constantGaussian_choices {J : Type*} (branches : Finset J)
    {m τ b strength ε : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hg : coupling strength ε ≠ 0) (noise : C(UnitTorus, ℂ)) (A : J → UnitTorusOperator)
    (hSym : ∀ j ∈ branches, ∀ x y, ⟪A j x, y⟫_ℂ = ⟪x, A j y⟫_ℂ)
    (f : UnitTorusL2) (w : J → ℝ → ℝ) (Kw B C : J → ℝ≥0)
    (hw : ∀ j ∈ branches, LipschitzWith (Kw j) (w j))
    (hW : ∀ j ∈ branches, ∀ t, 0 ≤ w j t ∧ w j t ≤ 1)
    (hGood :
      let K := cutoffGreen m τ hm hτ
      let U (j : J) (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A j
      ∀ j ∈ branches, ∀ t, w j t ≠ 0 → IsUnit (1 - U j t * K) ∧
        ‖U j t‖ ≤ B j ∧ ‖Ring.inverse (1 - U j t * K)‖ ≤ C j) :
    let K := cutoffGreen m τ hm hτ
    let U (j : J) (t : ℝ) := torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A j
    let F (j : J) (t : ℝ) := (⟪f, effectivePotential K (U j t) f⟫_ℂ).re
    let v (j : J) (t : ℝ) := (1 + K * effectivePotential K (U j t) : UnitTorusOperator) f
    let R (j : J) (t : ℝ) := ∫ x, (if |coupling strength ε * ((noise x).re + t)| < b / ε ^ 2
      then coupling strength ε else 0) * ‖v j t x‖ ^ 2
    (∫ t, t * ∑ j ∈ branches, w j t * F j t ∂ProbabilityTheory.gaussianReal 0 1) =
      (∫ t, ∑ j ∈ branches, w j t * R j t ∂ProbabilityTheory.gaussianReal 0 1) +
        ∫ t, ∑ j ∈ branches, deriv (w j) t * F j t ∂ProbabilityTheory.gaussianReal 0 1 := by
  intro K U F v R
  let L : ℝ≥0 := ⟨|coupling strength ε|, abs_nonneg _⟩
  let BF (j : J) := C j * B j * ‖f‖₊ ^ 2
  let KF (j : J) := C j * L * (1 + ‖K‖₊ * (C j * B j)) * ‖f‖₊ ^ 2
  have hU (j : J) : LipschitzWith L (U j) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm]
    change ‖torusMultiplicationCLM (constantGaussianClampedPotential b strength ε noise t) + A j -
      (torusMultiplicationCLM (constantGaussianClampedPotential b strength ε noise s) + A j)‖ ≤ _
    rw [add_sub_add_right_eq_sub, ← map_sub, torusMultiplicationCLM_apply]
    exact (torusMultiplication_norm_le _).trans
      (by simpa only [dist_eq_norm, L] using
        (lipschitzWith_constantGaussianClampedPotential b strength ε noise).dist_le_mul t s)
  have hFL (j : J) (hj : j ∈ branches) : LipschitzOnWith (KF j) (F j) {t | w j t ≠ 0} :=
    lipschitzOnWith_effectivePotential_quadratic_of_unit_bounds K (U j) f _ (hU j)
      (fun t ht ↦ (hGood j hj t ht).1) (fun t ht ↦ (hGood j hj t ht).2.1)
      (fun t ht ↦ (hGood j hj t ht).2.2)
  have hFB (j : J) (hj : j ∈ branches) (t : ℝ) (ht : w j t ≠ 0) : ‖F j t‖ ≤ BF j := by
    have hV : ‖effectivePotential K (U j t)‖ ≤ (C j : ℝ) * B j := (norm_mul_le _ _).trans
      (mul_le_mul (hGood j hj t ht).2.2 (hGood j hj t ht).2.1 (norm_nonneg _) (NNReal.coe_nonneg _))
    exact (abs_quadraticPairing_le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hV (sq_nonneg _))
  have hFM (j : J) (hj : j ∈ branches) : Measurable (F j) := by
    have hPair : Continuous (fun V : UnitTorusOperator ↦ (⟪f, V f⟫_ℂ).re) :=
      Complex.continuous_re.comp
        (continuous_const.inner (ContinuousLinearMap.apply ℂ UnitTorusL2 f).continuous)
    exact hPair.measurable.comp
      ((measurable_effectivePotential_of_operator K).comp (hU j).continuous.measurable)
  rw [gaussianReal_integral_mul_supported_choices branches w F Kw KF BF hw hW hFL hFB hFM]
  congr 1
  apply integral_congr_ae
  have hDerivative (j : J) (hj : j ∈ branches) :
      ∀ᵐ t ∂ProbabilityTheory.gaussianReal 0 1, w j t ≠ 0 → deriv (F j) t = R j t := by
    have h := ae_constantGaussian_effectivePotential_quadratic_derivative hm hτ hb hg noise
      (A j) (hSym j hj) f
    have h' : ∀ᵐ t ∂ProbabilityTheory.gaussianReal 0 1,
        IsUnit (1 - U j t * K) → HasDerivAt (F j) (R j t) t :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le h
    exact h'.mono fun t ht hwt ↦ (ht (hGood j hj t hwt).1).deriv
  have hAll := (eventually_all_finset branches).mpr hDerivative
  exact hAll.mono fun t ht ↦ Finset.sum_congr rfl fun j hj ↦ by
    by_cases hwt : w j t = 0
    · simp [hwt]
    · rw [ht j hj hwt]

namespace ActivationDecisionTree

/-- Every conditional branch probability lies in `[0,1]`. -/
def ValidProbabilities (t : ℝ) : {n : ℕ} → ActivationDecisionTree n → Prop
  | _, .empty => True
  | _, .split d next => 0 ≤ d.probability t ∧ d.probability t ≤ 1 ∧
      ∀ b, (next b).ValidProbabilities t

/-- Expected sum of the absolute probability derivatives along the states
that precede each decision. -/
def probabilityDerivativeCost (t : ℝ) : {n : ℕ} → ActivationDecisionTree n → ℝ
  | _, .empty => 0
  | _, .split d next => |d.probabilityDeriv t| +
      ∑ b : Bool, d.factor t b * (next b).probabilityDerivativeCost t

theorem weight_nonneg_of_valid {n : ℕ} (tree : ActivationDecisionTree n) (t : ℝ)
    (h : tree.ValidProbabilities t) (p : History n) : 0 ≤ tree.weight t p := by
  induction tree with
  | empty => exact zero_le_one
  | split d next ih =>
    have hF (b : Bool) : 0 ≤ d.factor t b := by
      cases b <;> simp [ActivationDecision.factor, h.1, sub_nonneg.mpr h.2.1]
    exact mul_nonneg (hF _) (ih _ (h.2.2 _) _)

/-- Summing the absolute derivatives over all histories eliminates the
later decisions. The factor of two counts the two outcomes at the
differentiated node. -/
theorem sum_abs_weightDeriv_le_probabilityDerivativeCost {n : ℕ}
    (tree : ActivationDecisionTree n) (t : ℝ) (h : tree.ValidProbabilities t) :
    (∑ p : History n, |tree.weightDeriv t p|) ≤ 2 * tree.probabilityDerivativeCost t := by
  induction tree with
  | empty => simp [weightDeriv, probabilityDerivativeCost]
  | @split n d next ih =>
    have hF (b : Bool) : 0 ≤ d.factor t b := by
      cases b <;> simp [ActivationDecision.factor, h.1, sub_nonneg.mpr h.2.1]
    have hD (b : Bool) : |d.factorDeriv t b| = |d.probabilityDeriv t| := by
      cases b <;> simp [ActivationDecision.factorDeriv]
    have hSum :
        (∑ p : History (n + 1), |(.split d next : ActivationDecisionTree (n + 1)).weightDeriv t p|) =
          ∑ b : Bool, ∑ q : History n,
            |d.factorDeriv t b * (next b).weight t q +
              d.factor t b * (next b).weightDeriv t q| := Fintype.sum_prod_type _
    rw [hSum]
    calc
      _ ≤ ∑ b : Bool, ∑ q : History n,
          (|d.probabilityDeriv t| * (next b).weight t q +
            d.factor t b * |(next b).weightDeriv t q|) := by
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro q _
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, hD, abs_of_nonneg ((next b).weight_nonneg_of_valid t (h.2.2 b) q),
          abs_of_nonneg (hF b)]
      _ ≤ ∑ b : Bool, (|d.probabilityDeriv t| +
          d.factor t b * (2 * (next b).probabilityDerivativeCost t)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_weight, mul_one]
        exact add_le_add_left
          (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ih b (h.2.2 b)) (hF b)) _
      _ = _ := by
        simp only [probabilityDerivativeCost, Fintype.sum_bool]
        ring

theorem abs_sum_weightDeriv_mul_le_probabilityDerivativeCost {n : ℕ}
    (tree : ActivationDecisionTree n) (t : ℝ) (h : tree.ValidProbabilities t)
    (F : History n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hBound : ∀ p, |F p| ≤ B) :
    |∑ p : History n, tree.weightDeriv t p * F p| ≤
      2 * B * tree.probabilityDerivativeCost t := by
  have hSum : |∑ p : History n, tree.weightDeriv t p * F p| ≤
      ∑ p : History n, |tree.weightDeriv t p| * B := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hBound p) (abs_nonneg _)
  refine hSum.trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right
    (tree.sum_abs_weightDeriv_le_probabilityDerivativeCost t h) hB).trans_eq (by ring)

end ActivationDecisionTree

namespace ActivationDecisionTree

/-- Integrating an observable of the successive uniform marks is exactly
the finite expectation over the decision histories. -/
theorem integral_comp_draw {n : ℕ} (tree : ActivationDecisionTree n)
    (err : ℕ → ℝ) (t : ℝ) (h : tree.ScoreBound err t) (F : History n → ℝ) :
    (∫ u, F (tree.draw t u) ∂marksMeasure n) = ∑ p, tree.weight t p * F p := by
  letI : MeasurableSpace (History n) := ⊤
  letI : MeasurableSingletonClass (History n) := ⟨fun _ ↦ trivial⟩
  let μ := (marksMeasure n).map (tree.draw t)
  have hD : Measurable (tree.draw t) := measurable_to_countable' fun p ↦ tree.measurableSet_drawFiber t p
  have hF : Measurable F := measurable_of_finite F
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_map hD.aemeasurable
  have hFI : Integrable F μ := (integrable_const (∑ p, ‖F p‖)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun p ↦ Finset.single_le_sum (fun q _ ↦ norm_nonneg (F q)) (Finset.mem_univ p))
  rw [← integral_map hD.aemeasurable hF.aestronglyMeasurable]
  change (∫ p, F p ∂μ) = _
  rw [integral_fintype F hFI]
  apply Finset.sum_congr rfl
  intro p _
  rw [Measure.real_def, Measure.map_apply hD (measurableSet_singleton p)]
  change ((marksMeasure n {u | tree.draw t u = p}).toReal) * F p = _
  rw [tree.marksMeasure_drawFiber err t h p, ENNReal.toReal_ofReal (tree.weight_nonneg err t h p)]

end ActivationDecisionTree

/-- Conditional Gaussian integration by parts on the actual product of
uniform decision marks, for the clipped screened effective potential. -/
theorem gaussianReal_integral_marks_constantGaussian_choices
    {n : ℕ} (tree : ActivationDecisionTree n) (err : ℕ → ℝ)
    (hScore : ∀ t, tree.ScoreBound err t)
    {m τ b strength ε : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hb : 0 ≤ b)
    (hg : coupling strength ε ≠ 0) (noise : C(UnitTorus, ℂ))
    (A : ActivationDecisionTree.History n → UnitTorusOperator)
    (hSym : ∀ p, (A p).IsSymmetric) (f : UnitTorusL2)
    (Kw B C : ActivationDecisionTree.History n → ℝ≥0)
    (hW : ∀ p, LipschitzWith (Kw p) (fun t ↦ tree.weight t p))
    (hGood : let K := cutoffGreen m τ hm hτ
      let U (p : ActivationDecisionTree.History n) (t : ℝ) :=
        torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A p
      ∀ p t, tree.weight t p ≠ 0 → IsUnit (1 - U p t * K) ∧
        ‖U p t‖ ≤ B p ∧ ‖Ring.inverse (1 - U p t * K)‖ ≤ C p) :
    let K := cutoffGreen m τ hm hτ
    let U (p : ActivationDecisionTree.History n) (t : ℝ) :=
      torusMultiplication (constantGaussianClampedPotential b strength ε noise t) + A p
    let F (p : ActivationDecisionTree.History n) (t : ℝ) := (⟪f, effectivePotential K (U p t) f⟫_ℂ).re
    let v (p : ActivationDecisionTree.History n) (t : ℝ) :=
      (1 + K * effectivePotential K (U p t) : UnitTorusOperator) f
    let R (p : ActivationDecisionTree.History n) (t : ℝ) :=
      ∫ x, (if |coupling strength ε * ((noise x).re + t)| < b / ε ^ 2
        then coupling strength ε else 0) * ‖v p t x‖ ^ 2
    (∫ t, t * (∫ u, F (tree.draw t u) t ∂ActivationDecisionTree.marksMeasure n)
      ∂ProbabilityTheory.gaussianReal 0 1) =
      (∫ t, (∫ u, R (tree.draw t u) t ∂ActivationDecisionTree.marksMeasure n)
        ∂ProbabilityTheory.gaussianReal 0 1) +
      ∫ t, ∑ p, deriv (fun s ↦ tree.weight s p) t * F p t ∂ProbabilityTheory.gaussianReal 0 1 := by
  intro K U F v R
  have hMark (t : ℝ) (G : ActivationDecisionTree.History n → ℝ) :
      (∫ u, G (tree.draw t u) ∂ActivationDecisionTree.marksMeasure n) =
        ∑ p, tree.weight t p * G p := tree.integral_comp_draw err t (hScore t) G
  rw [show (fun t ↦ t * (∫ u, F (tree.draw t u) t ∂ActivationDecisionTree.marksMeasure n)) =
      (fun t ↦ t * ∑ p, tree.weight t p * F p t) from funext fun t ↦
        congrArg (t * ·) (hMark t (fun p ↦ F p t))]
  rw [show (fun t ↦ ∫ u, R (tree.draw t u) t ∂ActivationDecisionTree.marksMeasure n) =
      (fun t ↦ ∑ p, tree.weight t p * R p t) from funext fun t ↦ hMark t (fun p ↦ R p t)]
  exact gaussianReal_integral_mul_constantGaussian_choices Finset.univ hm hτ hb hg noise A
    (fun p _ ↦ hSym p) f (fun p t ↦ tree.weight t p) Kw B C
    (fun p _ ↦ hW p) (fun p _ t ↦ ⟨tree.weight_nonneg err t (hScore t) p, by
      rw [← tree.sum_weight t]
      exact Finset.single_le_sum (fun q _ ↦ tree.weight_nonneg err t (hScore t) q) (Finset.mem_univ p)⟩)
    (fun p _ t hw ↦ hGood p t hw)

end
end FixedMass
