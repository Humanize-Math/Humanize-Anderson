import PaperAlignment.SmoothSeries

/-! Classical real smooth representatives for the quadratic tests of Theorem 1.1.
Smoothness on the flat torus means smoothness of the periodic lift to ℝ⁴. -/
noncomputable section
namespace Critical.SmoothReal
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

private def term (f : UnitTorusL2) (k : Grid 4) : C(UnitTorus, ℂ) :=
  (torusOperatorFourierBasis 1).repr f k • torusFourierMonomial (L:=1) k

variable {f : UnitTorusL2}

private theorem uniform_sum (hf : SmoothReal f) : Summable (term f) := by
  have ha : Summable (fun k => ‖(torusOperatorFourierBasis 1).repr f k‖) := by
    simpa using hf.2 0
  apply Summable.of_norm_bounded _ ha
  intro k
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  rw [term, ContinuousMap.smul_apply, smul_eq_mul, norm_mul, monomial_norm, mul_one]

private def series (f : UnitTorusL2) : C(UnitTorus, ℂ) := ∑' k, term f k

private theorem series_ae (hf : SmoothReal f) :
    ⇑f =ᵐ[(volume : Measure UnitTorus)] ⇑(series f) := by
  let η := ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure UnitTorus) ℂ
  have he : η (series f) = f := by
    apply ((uniform_sum hf).hasSum.mapL η).unique
    apply ((torusOperatorFourierBasis 1).hasSum_repr f).congr_fun
    intro k
    rw [term, map_smul, torusOperatorFourierBasis_apply]
    unfold η
    rw [torusOperatorMode_toLp, one_pow, Complex.ofReal_one, one_smul]
  exact (congrArg (fun u : UnitTorusL2 => ⇑u) he).symm ▸
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) (series f)

private theorem series_lift (hf : SmoothReal f) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 => series f (torusProjection4 1 x)) := by
  have he (x : UnitTorus) : series f x =
      ∑' k, torusFourierMonomial (L:=1) k x • (torusOperatorFourierBasis 1).repr f k := by
    rw [series, ← ContinuousMap.tsum_apply (uniform_sum hf)]
    apply tsum_congr
    intro k
    rw [term, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  simp_rw [he]
  exact series_smooth hf.2

/-- The real part of the uniformly convergent Fourier series. -/
def representative (f : UnitTorusL2) : C(UnitTorus, ℝ) :=
  ⟨fun x => (series f x).re, Complex.continuous_re.comp (series f).continuous⟩

theorem representative_smooth (hf : SmoothReal f) :
    ContDiff ℝ ∞ (fun x : Coordinates 4 => representative f (torusProjection4 1 x)) :=
  Complex.reCLM.contDiff.comp (series_lift hf)

theorem representative_ae (hf : SmoothReal f) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (representative f x : ℂ) := by
  filter_upwards [series_ae hf, hf.1] with x hx hzero
  change f x = ((series f x).re : ℂ)
  rw [← hx]
  exact Complex.ext rfl (by simpa using hzero)

/-- Every Fourier-smooth real test has a real, classically smooth periodic
representative of the very same L² vector. -/
theorem exists_representative (hf : SmoothReal f) :
    ∃ F : C(UnitTorus, ℝ), ContDiff ℝ ∞ (fun x : Coordinates 4 => F (torusProjection4 1 x)) ∧
      ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (F x : ℂ) :=
  ⟨representative f, representative_smooth hf, representative_ae hf⟩

end Critical.SmoothReal

