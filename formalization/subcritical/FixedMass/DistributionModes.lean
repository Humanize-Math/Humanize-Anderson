import FixedMass.Main
import PAM4D.NoiseLinear

/-!
# Real torus mode probes

The real and imaginary parts of the torus characters are bounded by one.
At fixed mass the Green operator acts on each of them by the real
Fourier multiplier. In particular every finite diagonal probe used for
kernel polarization is an admissible `PhysicalProbe`.
-/

open Filter Function MeasureTheory PAM4D
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

noncomputable section

namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev RealTorusMode := Grid 4 × Bool

def realTorusModeFn (i : RealTorusMode) (x : UnitTorus) : ℝ :=
  if i.2 then (torusFourierMonomial (L := 1) i.1 x).im
  else (torusFourierMonomial (L := 1) i.1 x).re

theorem continuous_realTorusModeFn (i : RealTorusMode) : Continuous (realTorusModeFn i) := by
  rcases i with ⟨k, b⟩
  cases b
  · exact Complex.continuous_re.comp (torusFourierMonomial (L := 1) k).continuous
  · exact Complex.continuous_im.comp (torusFourierMonomial (L := 1) k).continuous

private theorem unitTorusMonomial_norm (k : Grid 4) (x : UnitTorus) :
    ‖torusFourierMonomial (L := 1) k x‖ = 1 := by
  simp [torusFourierMonomial, norm_prod, Circle.norm_coe]

theorem abs_realTorusModeFn (i : RealTorusMode) (x : UnitTorus) :
    |realTorusModeFn i x| ≤ 1 := by
  rcases i with ⟨k, b⟩
  cases b
  · exact (Complex.abs_re_le_norm _).trans_eq (unitTorusMonomial_norm k x)
  · exact (Complex.abs_im_le_norm _).trans_eq (unitTorusMonomial_norm k x)

private theorem realTorusModeFn_memLp (i : RealTorusMode) :
    MemLp (realTorusModeFn i) 2 (volume : Measure UnitTorus) :=
  MemLp.of_bound (continuous_realTorusModeFn i).aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_realTorusModeFn i x)

def realTorusMode (i : RealTorusMode) : RealTorusL2 :=
  (realTorusModeFn_memLp i).toLp (realTorusModeFn i)

theorem realTorusMode_coe (i : RealTorusMode) :
    ⇑(realTorusMode i) =ᵐ[(volume : Measure UnitTorus)] realTorusModeFn i :=
  (realTorusModeFn_memLp i).coeFn_toLp

private theorem complexRealTorusModeFn_memLp (i : RealTorusMode) :
    MemLp (fun x ↦ (realTorusModeFn i x : ℂ)) 2 (volume : Measure UnitTorus) :=
  MemLp.of_bound (Complex.continuous_ofReal.comp
    (continuous_realTorusModeFn i)).aestronglyMeasurable 1
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_realTorusModeFn i x)

def complexRealTorusMode (i : RealTorusMode) : UnitTorusL2 :=
  (complexRealTorusModeFn_memLp i).toLp _

theorem complexRealTorusMode_coe (i : RealTorusMode) :
    ⇑(complexRealTorusMode i) =ᵐ[(volume : Measure UnitTorus)]
      (fun x ↦ (realTorusModeFn i x : ℂ)) :=
  (complexRealTorusModeFn_memLp i).coeFn_toLp

private theorem unitTorusMode_coe (k : Grid 4) :
    ⇑(torusOperatorMode 1 k) =ᵐ[(volume : Measure UnitTorus)]
      torusFourierMonomial (L := 1) k := by
  filter_upwards [torusOperatorMode_coe (L := 1) k] with x hx
  simpa [torusOperatorModeFn, torusFourierMonomial] using hx

theorem complexRealTorusMode_cos (k : Grid 4) :
    complexRealTorusMode (k, false) =
      ((1 / 2 : ℝ) : ℂ) • (torusOperatorMode 1 k + torusOperatorMode 1 (-k)) := by
  apply Lp.ext
  filter_upwards [complexRealTorusMode_coe (k, false), unitTorusMode_coe k,
    unitTorusMode_coe (-k),
    Lp.coeFn_smul ((1 / 2 : ℝ) : ℂ) (torusOperatorMode 1 k + torusOperatorMode 1 (-k)),
    Lp.coeFn_add (torusOperatorMode 1 k) (torusOperatorMode 1 (-k))]
      with x hC hPos hNeg hSmul hAdd
  rw [hC, hSmul, Pi.smul_apply, hAdd, Pi.add_apply, hPos, hNeg, torusFourierMonomial_neg]
  apply Complex.ext <;> (simp [realTorusModeFn, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring)

theorem complexRealTorusMode_sin (k : Grid 4) :
    complexRealTorusMode (k, true) =
      (((-(1 / 2) : ℝ) : ℂ) * Complex.I) •
        (torusOperatorMode 1 k - torusOperatorMode 1 (-k)) := by
  apply Lp.ext
  filter_upwards [complexRealTorusMode_coe (k, true), unitTorusMode_coe k,
    unitTorusMode_coe (-k),
    Lp.coeFn_smul (((-(1 / 2) : ℝ) : ℂ) * Complex.I)
      (torusOperatorMode 1 k - torusOperatorMode 1 (-k)),
    Lp.coeFn_sub (torusOperatorMode 1 k) (torusOperatorMode 1 (-k))]
      with x hC hPos hNeg hSmul hSub
  rw [hC, hSmul, Pi.smul_apply, hSub, Pi.sub_apply, hPos, hNeg, torusFourierMonomial_neg]
  apply Complex.ext <;> (simp [realTorusModeFn, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring)

/-- The real scalar Green multiplier for a torus frequency. -/
def unitGreenMultiplier (m : ℝ) (k : Grid 4) : ℝ :=
  (m + squareSum (periodicFrequency 1 k))⁻¹

theorem unitGreenMultiplier_nonneg (m : ℝ) (hm : 0 < m) (k : Grid 4) :
    0 ≤ unitGreenMultiplier m k :=
  inv_nonneg.mpr (add_nonneg hm.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem unitGreenMultiplier_le (m : ℝ) (hm : 0 < m) (k : Grid 4) :
    unitGreenMultiplier m k ≤ m⁻¹ :=
  inv_le_inv₀ (lt_of_lt_of_le hm (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) hm
    |>.mpr (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem unitGreenMultiplier_neg (m : ℝ) (k : Grid 4) :
    unitGreenMultiplier m (-k) = unitGreenMultiplier m k := by
  unfold unitGreenMultiplier squareSum
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp [periodicFrequency, gridPoint, mul_neg]

theorem bareGreen_torusOperatorMode (m : ℝ) (hm : 0 < m) (k : Grid 4) :
    bareGreen m hm (torusOperatorMode 1 k) =
      (unitGreenMultiplier m k : ℂ) • torusOperatorMode 1 k := by
  classical
  let e := (torusOperatorFourierBasis 1).repr
  apply e.injective
  ext j
  change e (bareGreen m hm (torusOperatorMode 1 k)) j =
    e ((unitGreenMultiplier m k : ℂ) • torusOperatorMode 1 k) j
  have hrepr : e (torusOperatorMode 1 k) j = if j = k then 1 else 0 := by
    rw [← torusOperatorFourierBasis_apply]
    simpa [e, lp.single_apply, Pi.single_apply, eq_comm] using congrArg (fun v : lp (fun _ : Grid 4 ↦ ℂ) 2 ↦ v j)
      ((torusOperatorFourierBasis 1).repr_self k)
  unfold bareGreen
  rw [show e = (torusOperatorFourierBasis 1).repr from rfl, torusFreeResolvent_repr]
  rw [map_smul]
  change torusFreeResolventSymbol 1 (m : ℂ) j * e (torusOperatorMode 1 k) j =
    (unitGreenMultiplier m k : ℂ) * e (torusOperatorMode 1 k) j
  rw [hrepr]
  split_ifs with hj
  · subst j
    simp [unitGreenMultiplier, torusFreeResolventSymbol]
  · simp

theorem bareGreen_complexRealTorusMode (m : ℝ) (hm : 0 < m) (i : RealTorusMode) :
    bareGreen m hm (complexRealTorusMode i) =
      (unitGreenMultiplier m i.1 : ℂ) • complexRealTorusMode i := by
  rcases i with ⟨k, b⟩
  cases b
  · rw [complexRealTorusMode_cos, map_smul, map_add, bareGreen_torusOperatorMode,
      bareGreen_torusOperatorMode, unitGreenMultiplier_neg, ← smul_add, smul_comm]
  · rw [complexRealTorusMode_sin, map_smul, map_sub, bareGreen_torusOperatorMode,
      bareGreen_torusOperatorMode, unitGreenMultiplier_neg, ← smul_sub, smul_comm]

/-- The Green image of the mode, as a real periodic function. -/
def realGreenModeFn (m : ℝ) (i : RealTorusMode) (x : UnitTorus) : ℝ :=
  unitGreenMultiplier m i.1 * realTorusModeFn i x

theorem continuous_realGreenModeFn (m : ℝ) (i : RealTorusMode) :
    Continuous (realGreenModeFn m i) :=
  continuous_const.mul (continuous_realTorusModeFn i)

theorem realGreenMode_coe (m : ℝ) (hm : 0 < m) (i : RealTorusMode) :
    ⇑(bareGreen m hm (complexRealTorusMode i)) =ᵐ[(volume : Measure UnitTorus)]
      fun x ↦ (realGreenModeFn m i x : ℂ) := by
  rw [bareGreen_complexRealTorusMode]
  filter_upwards [Lp.coeFn_smul (unitGreenMultiplier m i.1 : ℂ) (complexRealTorusMode i),
    complexRealTorusMode_coe i] with x hS hF
  rw [hS, Pi.smul_apply, hF]
  simp [realGreenModeFn, Complex.ofReal_mul, smul_eq_mul]

theorem abs_realGreenModeFn (m : ℝ) (hm : 0 < m) (i : RealTorusMode) (x : UnitTorus) :
    |realGreenModeFn m i x| ≤ m⁻¹ := by
  rw [realGreenModeFn, abs_mul, abs_of_nonneg (unitGreenMultiplier_nonneg m hm _)]
  exact (mul_le_of_le_one_right (unitGreenMultiplier_nonneg m hm _)
    (abs_realTorusModeFn i x)).trans (unitGreenMultiplier_le m hm _)

private theorem greenModeProduct_memLp (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    MemLp (fun x ↦ realGreenModeFn m i x * realGreenModeFn m j x)
      2 (volume : Measure UnitTorus) :=
  MemLp.of_bound ((continuous_realGreenModeFn m i).mul
    (continuous_realGreenModeFn m j)).aestronglyMeasurable (m⁻¹ * m⁻¹)
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_realGreenModeFn m hm i x) (abs_realGreenModeFn m hm j x)
        (abs_nonneg _) (inv_nonneg.mpr hm.le))

def greenModeProduct (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) : RealTorusL2 :=
  (greenModeProduct_memLp m hm i j).toLp _

theorem greenModeProduct_coe (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    ⇑(greenModeProduct m hm i j) =ᵐ[(volume : Measure UnitTorus)]
      fun x ↦ realGreenModeFn m i x * realGreenModeFn m j x :=
  (greenModeProduct_memLp m hm i j).coeFn_toLp

theorem greenModeProduct_symm (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    greenModeProduct m hm i j = greenModeProduct m hm j i := by
  apply Lp.ext
  filter_upwards [greenModeProduct_coe m hm i j, greenModeProduct_coe m hm j i] with x hi hj
  rw [hi, hj, mul_comm]

/-- Every real mode can be tested against the noise. -/
def noiseModeProbe (m : ℝ) (hm : 0 < m) (i : RealTorusMode) : PhysicalProbe m hm where
  noiseTest := realTorusMode i
  test := 0
  real_test := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx
    rw [hx, Pi.zero_apply, Complex.zero_im]
  real_green := by
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx
    rw [hx, Pi.zero_apply, Complex.zero_im]
  green_memLp := by
    rw [map_zero]
    refine (memLp_congr_ae ?_).mp (memLp_const (0 : ℝ))
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hx
    rw [hx, Pi.zero_apply, Complex.zero_re, mul_zero]

@[simp]
theorem noiseModeProbe_greenTest (m : ℝ) (hm : 0 < m) (i : RealTorusMode) :
    (noiseModeProbe m hm i).greenTest = 0 := by
  apply Lp.ext
  filter_upwards [greenProductTest_coe m hm 0 0 (noiseModeProbe m hm i).green_memLp,
    Lp.coeFn_zero ℝ 2 (volume : Measure UnitTorus),
    Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)] with x hGp hZeroR hZeroC
  change (greenProductTest m hm 0 0 (noiseModeProbe m hm i).green_memLp) x = (0 : RealTorusL2) x
  simp [hGp, map_zero, hZeroC, hZeroR]

private theorem greenSum_coe (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    ⇑(bareGreen m hm (complexRealTorusMode i + complexRealTorusMode j)) =ᵐ[volume]
      fun x ↦ ((realGreenModeFn m i x + realGreenModeFn m j x : ℝ) : ℂ) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (bareGreen m hm (complexRealTorusMode i))
    (bareGreen m hm (complexRealTorusMode j)), realGreenMode_coe m hm i,
    realGreenMode_coe m hm j] with x hSum hi hj
  rw [hSum, Pi.add_apply, hi, hj, Complex.ofReal_add]

/-- The diagonal probe of the sum of two real Fourier modes. In
particular taking twice the same mode recovers its diagonal coefficient. -/
def sumModeProbe (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) : PhysicalProbe m hm where
  noiseTest := 0
  test := complexRealTorusMode i + complexRealTorusMode j
  real_test := by
    filter_upwards [Lp.coeFn_add (complexRealTorusMode i) (complexRealTorusMode j),
      complexRealTorusMode_coe i, complexRealTorusMode_coe j] with x hSum hi hj
    rw [hSum, Pi.add_apply, hi, hj, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, zero_add]
  real_green := by
    filter_upwards [greenSum_coe m hm i j] with x hx
    rw [hx, Complex.ofReal_im]
  green_memLp := by
    let f := realGreenModeFn m i + realGreenModeFn m j
    have hC : Continuous f := (continuous_realGreenModeFn m i).add (continuous_realGreenModeFn m j)
    have hM : MemLp (fun x ↦ f x * f x) 2 (volume : Measure UnitTorus) :=
      MemLp.of_bound (hC.mul hC).aestronglyMeasurable ((2 * m⁻¹) ^ 2)
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← pow_two]
          have h : |f x| ≤ 2 * m⁻¹ := by
            exact (abs_add_le (realGreenModeFn m i x) (realGreenModeFn m j x)).trans
              ((add_le_add (abs_realGreenModeFn m hm i x)
              (abs_realGreenModeFn m hm j x)).trans_eq (two_mul _).symm)
          exact pow_le_pow_left₀ (abs_nonneg _) h _)
    refine (memLp_congr_ae ?_).mp hM
    filter_upwards [greenSum_coe m hm i j] with x hx
    rw [hx, Complex.ofReal_re]
    rfl

theorem sumModeProbe_greenTest (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    (sumModeProbe m hm i j).greenTest =
      greenModeProduct m hm i i + (2 : ℝ) • greenModeProduct m hm i j +
        greenModeProduct m hm j j := by
  apply Lp.ext
  let u := complexRealTorusMode i + complexRealTorusMode j
  let a := greenModeProduct m hm i i
  let b := greenModeProduct m hm i j
  let c := greenModeProduct m hm j j
  filter_upwards [greenProductTest_coe m hm u u (sumModeProbe m hm i j).green_memLp,
    greenSum_coe m hm i j, greenModeProduct_coe m hm i i, greenModeProduct_coe m hm i j,
    greenModeProduct_coe m hm j j, Lp.coeFn_add (a + (2 : ℝ) • b) c,
    Lp.coeFn_add a ((2 : ℝ) • b), Lp.coeFn_smul (2 : ℝ) b] with x hg hu ha hb hc hsum hs hmul
  change (greenProductTest m hm u u (sumModeProbe m hm i j).green_memLp) x =
    (a + (2 : ℝ) • b + c) x
  change (bareGreen m hm u) x = _ at hu
  change a x = _ at ha
  change b x = _ at hb
  change c x = _ at hc
  rw [hg, hu, Complex.ofReal_re, hsum, Pi.add_apply, hs, Pi.add_apply, hmul, Pi.smul_apply,
    ha, hb, hc, smul_eq_mul]
  ring

end FixedMass
