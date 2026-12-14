import FixedMass.QuadraticTightnessFourier

/-!
# Operator evaluation of rapid Fourier tests

The pairing used in the compactness argument agrees with the quadratic
Haar-`L²` evaluation of the bounded physical operator.
-/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal InnerProductSpace

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem complexRealTorusMode_norm_le_one (i : RealTorusMode) :
    ‖complexRealTorusMode i‖ ≤ 1 :=
  unitTorusLp_norm_le_of_bound zero_le_one
    ((complexRealTorusMode_coe i).mono fun x hx ↦ by
      rw [hx, Complex.norm_real, Real.norm_eq_abs]
      exact abs_realTorusModeFn i x)

theorem summable_rapidModeSeries (f : UnitTorusRapidCoefficientSpace) :
    Summable fun i ↦ f.1 0 i • complexRealTorusMode i :=
  Summable.of_norm_bounded _ (rapidCoefficient_norm_hasSum f 0).summable fun i ↦ by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (complexRealTorusMode_norm_le_one i)

def unitTorusRapidCoefficientL2 (f : UnitTorusRapidCoefficientSpace) : UnitTorusL2 :=
  ∑' i, f.1 0 i • complexRealTorusMode i

theorem hasSum_unitTorusRapidCoefficientL2 (f : UnitTorusRapidCoefficientSpace) :
    HasSum (fun i ↦ f.1 0 i • complexRealTorusMode i) (unitTorusRapidCoefficientL2 f) :=
  (summable_rapidModeSeries f).hasSum

theorem unitTorusRapidCoefficientL2_smul (r : ℝ) (f : UnitTorusRapidCoefficientSpace) :
    unitTorusRapidCoefficientL2 (r • f) = r • unitTorusRapidCoefficientL2 f := by
  have h := (hasSum_unitTorusRapidCoefficientL2 f).const_smul r
  exact (h.congr_fun fun i ↦ by
    change (r * f.1 0 i) • complexRealTorusMode i = r • f.1 0 i • complexRealTorusMode i
    rw [smul_smul]).tsum_eq

private def operatorSymmetricPair (A : UnitTorusOperator) (f : UnitTorusL2) :
    UnitTorusL2 →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (Complex.reCLM.comp (((innerSL ℂ f).comp A).restrictScalars ℝ) +
    Complex.reCLM.comp ((innerSL ℂ (A f)).restrictScalars ℝ))

private theorem operatorSymmetricPair_apply (A : UnitTorusOperator) (f g : UnitTorusL2) :
    operatorSymmetricPair A f g =
      ((⟪f, A g⟫_ℂ).re + (⟪g, A f⟫_ℂ).re) / 2 := by
  change (2⁻¹ : ℝ) * ((⟪f, A g⟫_ℂ).re + (⟪A f, g⟫_ℂ).re) = _
  have hSym : (⟪A f, g⟫_ℂ).re = (⟪g, A f⟫_ℂ).re := by
    simpa only [Complex.conj_re] using congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) g (A f))
  rw [hSym]
  ring

private theorem operatorSymmetricPair_comm (A : UnitTorusOperator) (f g : UnitTorusL2) :
    operatorSymmetricPair A f g = operatorSymmetricPair A g f := by
  rw [operatorSymmetricPair_apply, operatorSymmetricPair_apply, add_comm]

/-- The distribution pairing is the symmetric real pairing of the operator
with the two synthesized rapid tests. -/
theorem fourierKernelBilinear_unitTorusOperatorDistribution (A : UnitTorusOperator)
    (f g : UnitTorusRapidCoefficientSpace) :
    fourierKernelBilinear one_le_unitTorusModeWeight (unitTorusOperatorDistribution A).1 f g =
      ((⟪unitTorusRapidCoefficientL2 f, A (unitTorusRapidCoefficientL2 g)⟫_ℂ).re +
        (⟪unitTorusRapidCoefficientL2 g, A (unitTorusRapidCoefficientL2 f)⟫_ℂ).re) / 2 := by
  let a := f.1 0
  let b := g.1 0
  let x := unitTorusRapidCoefficientL2 f
  let y := unitTorusRapidCoefficientL2 g
  let u := complexRealTorusMode
  let B := operatorSymmetricPair A
  let t (p : RealTorusMode × RealTorusMode) := B (u p.1) (u p.2) * (a p.1 * b p.2)
  let test := rapidCoefficientTensor one_le_unitTorusModeWeight f g
  let op := (unitTorusOperatorDistribution A).1
  have hEq (p : RealTorusMode × RealTorusMode) : op.coeff p * test.1 p = t p := by
    simp only [t, B, u, a, b, operatorSymmetricPair_apply, op, unitTorusOperatorDistribution_coeff,
      unitTorusOperatorPair]
    rfl
  have hs : Summable t := (op.pair_summable test).congr hEq
  change (∑' p, op.coeff p * test.1 p) = _
  simp_rw [hEq]
  rw [hs.tsum_prod (f := t), ← operatorSymmetricPair_apply]
  change (∑' i, ∑' j, t (i, j)) = B x y
  have hInner (i : RealTorusMode) : (∑' j, t (i, j)) = a i * B (u i) y := by
    have h := ((B (u i)).hasSum (hasSum_unitTorusRapidCoefficientL2 g)).mul_left (a i)
    exact (h.congr_fun fun j ↦ by
      change t (i, j) = a i * B (u i) (b j • u j)
      simp only [map_smul, smul_eq_mul, t]
      ring).tsum_eq
  simp_rw [hInner]
  rw [show B x y = B y x from operatorSymmetricPair_comm A x y]
  exact (((B y).hasSum (hasSum_unitTorusRapidCoefficientL2 f)).congr_fun fun i ↦ by
    change a i * B (u i) y = B y (a i • u i)
    rw [map_smul, smul_eq_mul, operatorSymmetricPair_comm A y (u i)]).tsum_eq

theorem unitTorusKernelQuadratic_operatorDistribution (A : UnitTorusOperator)
    (f : UnitTorusRapidCoefficientSpace) :
    unitTorusKernelQuadratic (unitTorusOperatorDistribution A) f =
      (⟪unitTorusRapidCoefficientL2 f, A (unitTorusRapidCoefficientL2 f)⟫_ℂ).re := by
  unfold unitTorusKernelQuadratic
  rw [fourierKernelBilinear_unitTorusOperatorDistribution]
  ring

def continuousRealMode (i : RealTorusMode) : C(UnitTorus, ℂ) :=
  ⟨fun x ↦ (realTorusModeFn i x : ℂ), Complex.continuous_ofReal.comp
    (continuous_realTorusModeFn i)⟩

private theorem continuousRealMode_norm (i : RealTorusMode) : ‖continuousRealMode i‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ ?_
  simpa [continuousRealMode, Complex.norm_real, Real.norm_eq_abs] using abs_realTorusModeFn i x

def continuousModesToL2 : C(UnitTorus, ℂ) →L[ℝ] UnitTorusL2 :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℝ

private theorem continuousModesToL2_mode (i : RealTorusMode) :
    continuousModesToL2 (continuousRealMode i) = complexRealTorusMode i := by
  refine Lp.ext ((ContinuousMap.coeFn_toLp (𝕜 := ℝ) (volume : Measure UnitTorus)
    (continuousRealMode i)).trans ?_)
  exact (complexRealTorusMode_coe i).symm

private theorem coeffSeries_exists_continuous_real
    (c : RealTorusMode → ℝ) (hc : Summable fun i ↦ |c i|) :
    ∃ F : C(UnitTorus, ℂ), (∀ x, (F x).im = 0) ∧
      continuousModesToL2 F = ∑' i, c i • complexRealTorusMode i := by
  have hs : Summable fun i ↦ c i • continuousRealMode i := by
    refine Summable.of_norm_bounded _ hc fun i ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (continuousRealMode_norm i)
  let F : C(UnitTorus, ℂ) := ∑' i, c i • continuousRealMode i
  refine ⟨F, ?_, ?_⟩
  · intro x
    let evap := Complex.imCLM.comp (ContinuousMap.evalCLM ℝ x)
    have h := evap.hasSum hs.hasSum
    have hx (i : RealTorusMode) : evap (c i • continuousRealMode i) = 0 := by
      change ((c i : ℝ) • (realTorusModeFn i x : ℂ)).im = 0
      simp [Complex.smul_im]
    change evap F = 0
    simpa only [hx, tsum_zero] using h.tsum_eq.symm
  · have h := continuousModesToL2.hasSum hs.hasSum
    exact ((h.congr_fun fun i ↦ by
      rw [map_smul, continuousModesToL2_mode]).tsum_eq).symm

/-- Every synthesized rapid test has a real continuous representative. -/
theorem unitTorusRapidCoefficientL2_exists_continuous_real (f : UnitTorusRapidCoefficientSpace) :
    ∃ F : C(UnitTorus, ℂ), (∀ x, (F x).im = 0) ∧
      unitTorusRapidCoefficientL2 f =ᵐ[(volume : Measure UnitTorus)] F := by
  have hf : Summable fun i ↦ |f.1 0 i| := by
    simpa only [Real.norm_eq_abs] using (rapidCoefficient_norm_hasSum f 0).summable
  obtain ⟨F, hF, hEq⟩ := coeffSeries_exists_continuous_real (fun i ↦ f.1 0 i) hf
  rw [← show continuousModesToL2 F = unitTorusRapidCoefficientL2 f from hEq]
  exact ⟨F, hF, ContinuousMap.coeFn_toLp (𝕜 := ℝ) (volume : Measure UnitTorus) F⟩

/-- The free Green multiplier maps a synthesized rapid test to a real
continuous representative, by the bound on its mode multipliers. -/
theorem bareGreen_rapidCoefficientL2_exists_continuous_real (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    ∃ F : C(UnitTorus, ℂ), (∀ x, (F x).im = 0) ∧
      bareGreen m hm (unitTorusRapidCoefficientL2 f) =ᵐ[(volume : Measure UnitTorus)] F := by
  let a (i : RealTorusMode) := f.1 0 i
  let c (i : RealTorusMode) := a i * unitGreenMultiplier m i.1
  have ha : Summable fun i ↦ |a i| := by
    simpa only [a, Real.norm_eq_abs] using (rapidCoefficient_norm_hasSum f 0).summable
  have hc : Summable fun i ↦ |c i| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun i ↦ ?_) (ha.mul_right m⁻¹)
    dsimp only [c]
    rw [abs_mul, abs_of_nonneg (unitGreenMultiplier_nonneg m hm _)]
    exact mul_le_mul_of_nonneg_left (unitGreenMultiplier_le m hm _) (abs_nonneg _)
  obtain ⟨F, hF, hEq⟩ := coeffSeries_exists_continuous_real c hc
  have hSum := ((bareGreen m hm).restrictScalars ℝ).hasSum (hasSum_unitTorusRapidCoefficientL2 f)
  have hG : (∑' i, c i • complexRealTorusMode i) = bareGreen m hm (unitTorusRapidCoefficientL2 f) := by
    apply HasSum.tsum_eq
    refine hSum.congr_fun fun i ↦ ?_
    change c i • complexRealTorusMode i = ((bareGreen m hm).restrictScalars ℝ)
      (a i • complexRealTorusMode i)
    rw [map_smul]
    change c i • complexRealTorusMode i = a i • bareGreen m hm (complexRealTorusMode i)
    have hM : bareGreen m hm (complexRealTorusMode i) =
        (unitGreenMultiplier m i.1 : ℝ) • complexRealTorusMode i := by
      rw [bareGreen_complexRealTorusMode]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    rw [hM, smul_smul]
  rw [← hG, ← hEq]
  exact ⟨F, hF, ContinuousMap.coeFn_toLp (𝕜 := ℝ) (volume : Measure UnitTorus) F⟩

/-- A synthesized rapid coefficient therefore supplies a physical quadratic
test with zero noise component. -/
def unitTorusRapidPhysicalProbe (m : ℝ) (hm : 0 < m) (f : UnitTorusRapidCoefficientSpace) :
    PhysicalProbe m hm where
  noiseTest := 0
  test := unitTorusRapidCoefficientL2 f
  real_test := by
    obtain ⟨F, hF, hEq⟩ := unitTorusRapidCoefficientL2_exists_continuous_real f
    exact hEq.mono fun x hx ↦ hx ▸ hF x
  real_green := by
    obtain ⟨F, hF, hEq⟩ := bareGreen_rapidCoefficientL2_exists_continuous_real m hm f
    exact hEq.mono fun x hx ↦ hx ▸ hF x
  green_memLp := by
    obtain ⟨F, _, hEq⟩ := bareGreen_rapidCoefficientL2_exists_continuous_real m hm f
    let H (x : UnitTorus) := (F x).re * (F x).re
    have hH : Continuous H :=
      (Complex.continuous_re.comp F.continuous).mul (Complex.continuous_re.comp F.continuous)
    have hL : MemLp H 2 (volume : Measure UnitTorus) :=
      hH.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
    exact MemLp.ae_eq (hEq.mono fun x hx ↦ congrArg (fun z : ℂ ↦ z.re * z.re) hx.symm) hL

theorem unitTorusRapidPhysicalProbe_greenTest_smul (m : ℝ) (hm : 0 < m)
    (r : ℝ) (f : UnitTorusRapidCoefficientSpace) :
    (unitTorusRapidPhysicalProbe m hm (r • f)).greenTest =
      r ^ 2 • (unitTorusRapidPhysicalProbe m hm f).greenTest := by
  let g := unitTorusRapidCoefficientL2 f
  let q := unitTorusRapidPhysicalProbe m hm f
  let q' := unitTorusRapidPhysicalProbe m hm (r • f)
  have hG : bareGreen m hm (unitTorusRapidCoefficientL2 (r • f)) =
      r • (bareGreen m hm g) := by
    rw [unitTorusRapidCoefficientL2_smul]
    exact ((bareGreen m hm).restrictScalars ℝ).map_smul r g
  apply Lp.ext
  filter_upwards [greenProductTest_coe m hm q'.test q'.test q'.green_memLp,
    greenProductTest_coe m hm q.test q.test q.green_memLp,
    Lp.coeFn_smul (r ^ 2) q.greenTest, Lp.coeFn_smul r (bareGreen m hm g)] with x hq' hq hr hGr
  change q'.greenTest x = (r ^ 2 • q.greenTest) x
  rw [hr, Pi.smul_apply, smul_eq_mul]
  change q'.greenTest x = _ at hq'
  change q.greenTest x = _ at hq
  rw [hq', hq]
  change (bareGreen m hm (unitTorusRapidCoefficientL2 (r • f)) x).re *
      (bareGreen m hm (unitTorusRapidCoefficientL2 (r • f)) x).re =
    r ^ 2 * ((bareGreen m hm g x).re * (bareGreen m hm g x).re)
  rw [hG, hGr, Pi.smul_apply, Complex.smul_re, smul_eq_mul]
  ring

theorem gaussianProbe_zeroNoise_smul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) P) (b r : ℝ) (g : RealTorusL2) :
    gaussianProbe W W' b 0 (r • g) =ᵐ[P] fun ω ↦ r * gaussianProbe W W' b 0 g ω := by
  have h := gaussianProbe_sum W W' (J := Fin 1) b (fun _ ↦ r) (fun _ ↦ 0) (fun _ ↦ g)
  simpa only [Fin.sum_univ_one, smul_zero] using h.symm

end
end FixedMass
