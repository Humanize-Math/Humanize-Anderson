import Critical.ScoreNoiseFresh
import Critical.ScoreNoiseWiener

/-!
# Cameron–Martin factors and their scores

The second component of a predictable pair is the direction of translation.
Its squared norm is the exact conditional variance after the tilt.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {T Ω : Type*} [MeasurableSpace T] [mΩ : MeasurableSpace Ω] {P : Measure T}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

def shift (m : RealTorusL2) (z : T) : ℝ := exp (pair W m z - ‖m‖^2/2)
def score (m h : RealTorusL2) (z : T) : ℝ := pair W h z - ⟪m,h⟫_ℝ
def square (h : RealTorusL2) : ℝ≥0 := (‖h‖^2).toNNReal

theorem square_val (h : RealTorusL2) : (square h : ℝ) = ‖h‖^2 :=
  Real.coe_toNNReal _ (sq_nonneg _)

theorem shift_pos (m : RealTorusL2) (z : T) : 0 < shift W m z := exp_pos _

private theorem pair_linear (m h : RealTorusL2) (s : ℝ) :
    (fun z => pair W m z + s*pair W h z) =ᵐ[P] W.evaluate (m + s • h) := by
  have hl := W.linearIsometry_coeFn (m + s • h)
  rw [map_add,map_smul] at hl
  filter_upwards [pair_ae W m,pair_ae W h,W.linearIsometry_coeFn m,
    W.linearIsometry_coeFn h,Lp.coeFn_smul s (W.linearIsometry h),
    Lp.coeFn_add (W.linearIsometry m) (s • W.linearIsometry h),hl] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₂,← h₃,← h₄,← h₇,h₆,Pi.add_apply,h₅,Pi.smul_apply,smul_eq_mul]

variable [IsProbabilityMeasure P]

theorem shift_transform (m h : RealTorusL2) (s : ℝ) :
    (∫⁻ z, ENNReal.ofReal (shift W m z) * moment s (score W m h z) ∂P) =
      normal s (square h) := by
  let u := m + s • h
  let c := -‖m‖^2 / 2 - s * ⟪m,h⟫_ℝ
  have hp := pair_linear W m h s
  have he : (fun z => ENNReal.ofReal (shift W m z) * moment s (score W m h z)) =ᵐ[P]
      fun z => ENNReal.ofReal (exp c) * moment 1 (W.evaluate u z) := by
    filter_upwards [hp] with z hz
    simp only [u,moment,score,shift,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,← hz]
    congr 2
    unfold c
    ring
  have hm : Measurable (fun z => moment 1 (W.evaluate u z)) :=
    (measurable_const.mul (W.measurable_evaluate _)).exp.ennreal_ofReal
  rw [lintegral_congr_ae he,lintegral_const_mul _ hm,
    gaussian_moment (whiteNoise_evaluate_gaussianReal_law W u)]
  simp only [normal,square_val,Real.coe_toNNReal _ (sq_nonneg _),
    ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add]
  congr 2
  unfold c u
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem shifted {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {j : ℕ} {Z : Ω → T} (q : Fresh μ ℱ j Z P)
    {m h : Ω → RealTorusL2} (hm : Measurable[ℱ j] m) (hh : Measurable[ℱ j] h) :
    Step μ ℱ j (fun ω => ENNReal.ofReal (shift W (m ω) (Z ω)))
      (fun ω => score W (m ω) (h ω) (Z ω)) (fun ω => square (h ω)) := by
  refine q.step (hm.prodMk hh) (D := fun z => ENNReal.ofReal (shift W z.1.1 z.2))
    (X := fun z => score W z.1.1 z.1.2 z.2) (U := fun x => square x.2)
    ?_ ?_ ?_ (fun x => shift_transform W x.1 x.2)
  · exact (((pair_measurable W).comp (measurable_fst.fst.prodMk measurable_snd)).sub
      ((measurable_fst.fst.norm.pow_const 2).div_const _)).exp.ennreal_ofReal
  · exact ((pair_measurable W).comp (measurable_fst.snd.prodMk measurable_snd)).sub
      (continuous_inner.measurable.comp measurable_fst)
  · simp only [square_val]
    exact measurable_snd.norm.pow_const _

end Critical.ScoreNoise
