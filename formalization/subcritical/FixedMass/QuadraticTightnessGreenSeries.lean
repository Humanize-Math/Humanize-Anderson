import FixedMass.QuadraticTightnessSynthesis

/-! The Green-square test is the absolutely convergent product of two
real mode expansions in Haar L². -/

open Filter Function MeasureTheory PAM4D
open scoped ENNReal InnerProductSpace

namespace FixedMass

noncomputable section

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def greenModeR (m : ℝ) (i : RealTorusMode) : C(UnitTorus, ℝ) :=
  ⟨realGreenModeFn m i, continuous_realGreenModeFn m i⟩

private def greenModeC (m : ℝ) (i : RealTorusMode) : C(UnitTorus, ℂ) :=
  (unitGreenMultiplier m i.1 : ℝ) • continuousRealMode i

private theorem greenModeC_apply (m : ℝ) (i : RealTorusMode) (x : UnitTorus) :
    greenModeC m i x = (greenModeR m i x : ℂ) := by
  change (unitGreenMultiplier m i.1 : ℝ) • (realTorusModeFn i x : ℂ) =
    (realGreenModeFn m i x : ℂ)
  rw [realGreenModeFn, Complex.ofReal_mul, Complex.real_smul]

private theorem greenModeR_norm (m : ℝ) (hm : 0 < m) (i : RealTorusMode) :
    ‖greenModeR m i‖ ≤ m⁻¹ :=
  (ContinuousMap.norm_le _ (inv_nonneg.mpr hm.le)).2 fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_realGreenModeFn m hm i x

private theorem greenModeC_norm (m : ℝ) (hm : 0 < m) (i : RealTorusMode) :
    ‖greenModeC m i‖ ≤ m⁻¹ :=
  (ContinuousMap.norm_le _ (inv_nonneg.mpr hm.le)).2 fun x ↦ by
    rw [greenModeC_apply, Complex.norm_real, Real.norm_eq_abs]
    exact abs_realGreenModeFn m hm i x

private theorem greenModeC_toL2 (m : ℝ) (hm : 0 < m) (i : RealTorusMode) :
    continuousModesToL2 (greenModeC m i) = bareGreen m hm (complexRealTorusMode i) := by
  apply Lp.ext
  have h := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) (greenModeC m i)
  filter_upwards [h, realGreenMode_coe m hm i] with x hx hG
  exact hx.trans ((greenModeC_apply m i x).trans hG.symm)

private theorem summable_smul_norm_of_mode_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : RealTorusMode → F}
    (a : RealTorusMode → ℝ) (ha : Summable (fun i ↦ |a i|))
    (B : ℝ) (hV : ∀ i, ‖v i‖ ≤ B) :
    Summable fun i ↦ ‖a i • v i‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (ha.mul_right B)
  exact (norm_smul_le (a i) (v i)).trans <| by
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hV i) (abs_nonneg _)

private def greenSeriesR (m : ℝ) (f : UnitTorusRapidCoefficientSpace) : C(UnitTorus, ℝ) :=
  ∑' i, f.1 0 i • greenModeR m i

private def greenSeriesC (m : ℝ) (f : UnitTorusRapidCoefficientSpace) : C(UnitTorus, ℂ) :=
  ∑' i, f.1 0 i • greenModeC m i

private theorem summable_rapidCoefficient_abs (f : UnitTorusRapidCoefficientSpace) :
    Summable (fun i ↦ |f.1 0 i|) := by
  simpa only [Real.norm_eq_abs] using (rapidCoefficient_norm_hasSum f 0).summable

private theorem summable_greenModeR_norm (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    Summable fun i ↦ ‖f.1 0 i • greenModeR m i‖ :=
  summable_smul_norm_of_mode_bound (F := C(UnitTorus, ℝ)) (v := greenModeR m)
    (fun i ↦ f.1 0 i) (summable_rapidCoefficient_abs f)
    m⁻¹ (greenModeR_norm m hm)

private theorem summable_greenModeC_norm (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    Summable fun i ↦ ‖f.1 0 i • greenModeC m i‖ :=
  summable_smul_norm_of_mode_bound (F := C(UnitTorus, ℂ)) (v := greenModeC m)
    (fun i ↦ f.1 0 i) (summable_rapidCoefficient_abs f)
    m⁻¹ (greenModeC_norm m hm)

private theorem greenSeriesC_re (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) (x : UnitTorus) :
    (greenSeriesC m f x).re = greenSeriesR m f x := by
  let cRe := Complex.reCLM.comp (ContinuousMap.evalCLM ℝ x)
  have hC := cRe.hasSum (summable_greenModeC_norm m hm f).of_norm.hasSum
  have hR := (ContinuousMap.evalCLM ℝ x).hasSum (summable_greenModeR_norm m hm f).of_norm.hasSum
  refine HasSum.unique (hC.congr_fun fun i ↦ ?_) hR
  change (f.1 0 i) * greenModeR m i x = ((f.1 0 i) • greenModeC m i x).re
  rw [Complex.smul_re, greenModeC_apply, Complex.ofReal_re, smul_eq_mul]

private theorem greenSeriesC_toL2 (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    continuousModesToL2 (greenSeriesC m f) = bareGreen m hm (unitTorusRapidCoefficientL2 f) := by
  have hC := continuousModesToL2.hasSum (summable_greenModeC_norm m hm f).of_norm.hasSum
  have hB := ((bareGreen m hm).restrictScalars ℝ).hasSum (hasSum_unitTorusRapidCoefficientL2 f)
  refine HasSum.unique (hC.congr_fun fun i ↦ ?_) hB
  change ((bareGreen m hm).restrictScalars ℝ) ((f.1 0 i) • complexRealTorusMode i) =
    continuousModesToL2 ((f.1 0 i) • greenModeC m i)
  rw [map_smul, map_smul, greenModeC_toL2 m hm]
  rfl

private def modesRToL2 : C(UnitTorus, ℝ) →L[ℝ] RealTorusL2 :=
  ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ

private theorem greenSeriesR_square_toL2 (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    modesRToL2 (greenSeriesR m f * greenSeriesR m f) =
      (unitTorusRapidPhysicalProbe m hm f).greenTest := by
  let H := greenSeriesR m f
  let HC := greenSeriesC m f
  let q := unitTorusRapidPhysicalProbe m hm f
  apply Lp.ext
  have hC : bareGreen m hm (unitTorusRapidCoefficientL2 f) =ᵐ[(volume : Measure UnitTorus)] HC := by
    rw [← greenSeriesC_toL2 m hm f]
    exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) HC
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) (H * H),
    hC, greenProductTest_coe m hm q.test q.test q.green_memLp] with x hx hCx hq
  change modesRToL2 (H * H) x = q.greenTest x
  have hP : H x = (bareGreen m hm q.test x).re :=
    (greenSeriesC_re m hm f x).symm.trans (congrArg Complex.re hCx).symm
  calc
    _ = H x * H x := hx
    _ = _ := (congrArg (fun z : ℝ ↦ z * z) hP).trans hq.symm

private theorem greenModeR_product_toL2 (m : ℝ) (hm : 0 < m) (i j : RealTorusMode) :
    modesRToL2 (greenModeR m i * greenModeR m j) = greenModeProduct m hm i j := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus)
    (greenModeR m i * greenModeR m j)).trans (greenModeProduct_coe m hm i j).symm

private theorem greenModeR_smul_product_toL2 (m : ℝ) (hm : 0 < m)
    (i j : RealTorusMode) (r s : ℝ) :
    modesRToL2 ((r • greenModeR m i) * (s • greenModeR m j)) =
      (r * s) • greenModeProduct m hm i j := by
  have heq : (r • greenModeR m i) * (s • greenModeR m j) =
      (r * s) • (greenModeR m i * greenModeR m j) := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [heq, map_smul, greenModeR_product_toL2 m hm]

/-- The product of the continuous real Green images, viewed as a white-noise
test in Haar L². -/
def unitTorusRapidGreenProduct (m : ℝ) (f k : UnitTorusRapidCoefficientSpace) : RealTorusL2 :=
  modesRToL2 (greenSeriesR m f * greenSeriesR m k)

theorem ae_unitTorusRapidGreenProduct (m : ℝ) (hm : 0 < m)
    (f k : UnitTorusRapidCoefficientSpace) :
    ⇑(unitTorusRapidGreenProduct m f k) =ᵐ[(volume : Measure UnitTorus)]
      (fun x ↦ (bareGreen m hm (unitTorusRapidCoefficientL2 f) x).re *
        (bareGreen m hm (unitTorusRapidCoefficientL2 k) x).re) := by
  have hC (a : UnitTorusRapidCoefficientSpace) :
      ⇑(bareGreen m hm (unitTorusRapidCoefficientL2 a)) =ᵐ[(volume : Measure UnitTorus)]
        ⇑(greenSeriesC m a) := by
    rw [← greenSeriesC_toL2 m hm a]
    exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus) (greenSeriesC m a)
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus)
    (greenSeriesR m f * greenSeriesR m k), hC f, hC k] with x hx hf hk
  calc
    _ = greenSeriesR m f x * greenSeriesR m k x := hx
    _ = _ := by rw [hf, hk, greenSeriesC_re m hm f x, greenSeriesC_re m hm k x]

/-- Expansion of the off-diagonal Green-product test as a product of two
absolutely convergent real Green-mode series. -/
theorem hasSum_unitTorusRapidGreenProduct (m : ℝ) (hm : 0 < m)
    (f k : UnitTorusRapidCoefficientSpace) :
    HasSum (fun p : RealTorusMode × RealTorusMode ↦
      (f.1 0 p.1 * k.1 0 p.2) • greenModeProduct m hm p.1 p.2)
      (unitTorusRapidGreenProduct m f k) := by
  let F (i : RealTorusMode) : C(UnitTorus, ℝ) := f.1 0 i • greenModeR m i
  let K (i : RealTorusMode) : C(UnitTorus, ℝ) := k.1 0 i • greenModeR m i
  have hF : Summable fun i : RealTorusMode ↦ ‖F i‖ := summable_greenModeR_norm m hm f
  have hK : Summable fun i : RealTorusMode ↦ ‖K i‖ := summable_greenModeR_norm m hm k
  have hProd : HasSum (fun p : RealTorusMode × RealTorusMode ↦ F p.1 * K p.2)
      (greenSeriesR m f * greenSeriesR m k) :=
    hF.of_norm.hasSum.mul hK.of_norm.hasSum (summable_mul_of_summable_norm (f := F) (g := K) hF hK)
  exact (modesRToL2.hasSum hProd).congr_fun fun p ↦
    (greenModeR_smul_product_toL2 m hm p.1 p.2 (f.1 0 p.1) (k.1 0 p.2)).symm

theorem hasSum_unitTorusRapidPhysicalProbe_greenTest (m : ℝ) (hm : 0 < m)
    (f : UnitTorusRapidCoefficientSpace) :
    HasSum (fun p : RealTorusMode × RealTorusMode ↦
      (f.1 0 p.1 * f.1 0 p.2) • greenModeProduct m hm p.1 p.2)
      (unitTorusRapidPhysicalProbe m hm f).greenTest := by
  rw [← greenSeriesR_square_toL2 m hm f]
  exact hasSum_unitTorusRapidGreenProduct m hm f f

end
end FixedMass
