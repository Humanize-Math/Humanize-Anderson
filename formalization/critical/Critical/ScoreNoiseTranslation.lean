import Critical.ScoreNoiseShift
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Cameron–Martin change of variables on the observed coordinates

The sample space of a white noise has no specified translation map.
Instead the density change is identified on the measurable product
of real observations, by all finite-dimensional characteristic functions.
-/
noncomputable section
namespace Critical.ScoreNoise
open PAM4D FixedMass MeasureTheory ProbabilityTheory Filter Set Real
open scoped FixedMass NNReal ENNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {T : Type*} [MeasurableSpace T] {P : Measure T}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)

def tilt (m : RealTorusL2) : Measure T :=
  P.withDensity (fun z => ENNReal.ofReal (shift W m z))

theorem measurable_shift (m : RealTorusL2) : Measurable (shift W m) :=
  (((pair_measurable W).comp (measurable_const.prodMk measurable_id)).sub_const _).exp

theorem measurable_score (m h : RealTorusL2) : Measurable (score W m h) :=
  ((pair_measurable W).comp (measurable_const.prodMk measurable_id)).sub_const _

variable [IsProbabilityMeasure P]

instance tilt_probability (m : RealTorusL2) : IsProbabilityMeasure (tilt W m) := by
  constructor
  rw [tilt,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simpa only [moment,normal,zero_mul,exp_zero,ENNReal.ofReal_one,mul_one,
    zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] using shift_transform W m 0 0

theorem score_law (m f : RealTorusL2) :
    (tilt W m).map (fun z => W.evaluate f z - ⟪m,f⟫_ℝ) = P.map (W.evaluate f) := by
  have ha : (fun z => W.evaluate f z - ⟪m,f⟫_ℝ) =ᵐ[tilt W m] score W m f := by
    filter_upwards [(pair_ae W f).filter_mono (withDensity_absolutelyContinuous P
      (fun z => ENNReal.ofReal (shift W m z))).ae_le] with z hz
    rw [score,hz]
  rw [Measure.map_congr ha]
  have he (s : ℝ) :
      (∫⁻ z, moment s (score W m f z) ∂tilt W m) = normal s (square f) := by
    have hf : Measurable (fun z => moment s (score W m f z)) :=
      (measurable_const.mul (measurable_score W m f)).exp.ennreal_ofReal
    rw [tilt,lintegral_withDensity_eq_lintegral_mul P (measurable_shift W m).ennreal_ofReal hf]
    exact shift_transform W m f s
  have hm : mgf (score W m f) (tilt W m) = mgf (W.evaluate f) P := by
    funext s
    rw [mgf_gaussianReal (whiteNoise_evaluate_gaussianReal_law W f),
      zero_mul,zero_add,mgf,integral_eq_lintegral_of_nonneg_ae
        (.of_forall fun _ => (exp_pos _).le)
        ((measurable_const.mul (measurable_score W m f)).exp.aestronglyMeasurable)]
    exact (congrArg ENNReal.toReal (he s)).trans (ENNReal.toReal_ofReal (exp_pos _).le)
  have hi : integrableExpSet (score W m f) (tilt W m) = univ := by
    ext s
    refine iff_of_true ?_ (mem_univ _)
    refine ⟨(measurable_const.mul (measurable_score W m f)).exp.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le)).mpr ?_⟩
    exact (he s).trans_lt ENNReal.ofReal_lt_top
  apply Measure.ext_of_complexMGF_eq (measurable_score W m f).aemeasurable
    (W.measurable_evaluate f).aemeasurable
  funext z
  exact eqOn_complexMGF_of_mgf hm (by simp [hi] : z ∈ {z : ℂ |
    z.re ∈ interior (integrableExpSet (score W m f) (tilt W m))})

variable {I : Type*}

def observe (f : I → RealTorusL2) (z : T) (i : I) := W.evaluate (f i) z

def translate (f : I → RealTorusL2) (m : RealTorusL2) (z : T) (i : I) :=
  W.evaluate (f i) z + ⟪m,f i⟫_ℝ

omit [IsProbabilityMeasure P] in
theorem observe_measurable (f : I → RealTorusL2) : Measurable (observe W f) :=
  measurable_pi_lambda _ fun _ => W.measurable_evaluate _

omit [IsProbabilityMeasure P] in
theorem translate_measurable (f : I → RealTorusL2) :
    Measurable (Function.uncurry (translate W f)) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact ((W.measurable_evaluate (f i)).comp measurable_snd).add
    ((continuous_id.inner (continuous_const (y := f i))).measurable.comp measurable_fst)

private theorem finite_weak [Fintype I] (m : RealTorusL2) (f : I → RealTorusL2) :
    (tilt W m).map (fun z i => W.evaluate (f i) z - ⟪m,f i⟫_ℝ) =
      P.map (observe W f) := by
  let e := (WithLp.equiv 2 (I → ℝ)).symm
  let X (z : T) : EuclideanSpace ℝ I := e (fun i => W.evaluate (f i) z - ⟪m,f i⟫_ℝ)
  let Y (z : T) : EuclideanSpace ℝ I := e (observe W f z)
  have he := (PiLp.continuous_equiv_symm 2 (fun _ : I => ℝ)).measurable
  have hx : Measurable X := he.comp (measurable_pi_lambda _ fun i =>
    (W.measurable_evaluate (f i)).sub_const _)
  have hy : Measurable Y := he.comp (observe_measurable W f)
  have h : (tilt W m).map X = P.map Y := by
    apply Measure.ext_of_charFun
    funext t
    let b := ∑ i, t i • f i
    have hb := W.ae_evaluate_finset_smul Finset.univ (fun i => t i) f
    have h₁ : (fun z => ⟪X z,t⟫_ℝ) =ᵐ[tilt W m] fun z => W.evaluate b z - ⟪m,b⟫_ℝ := by
      filter_upwards [hb.filter_mono (withDensity_absolutelyContinuous P
        (fun z => ENNReal.ofReal (shift W m z))).ae_le] with z hz
      unfold b
      rw [← hz,inner_sum]
      simp [X,e,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
        real_inner_smul_right,mul_sub,Finset.sum_sub_distrib]
    have h₂ : (fun z => ⟪Y z,t⟫_ℝ) =ᵐ[P] W.evaluate b := hb
    have hph : Continuous (fun x : EuclideanSpace ℝ I => ⟪x,t⟫_ℝ) :=
      continuous_id.inner continuous_const
    have heq : ((tilt W m).map X).map (fun x => ⟪x,t⟫_ℝ) =
        (P.map Y).map (fun x => ⟪x,t⟫_ℝ) := by
      rw [Measure.map_map hph.measurable hx,Measure.map_map hph.measurable hy]
      exact (Measure.map_congr h₁).trans ((score_law W m b).trans (Measure.map_congr h₂).symm)
    let g (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)
    have hg : Continuous g := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    change (∫ y, g ⟪y,t⟫_ℝ ∂(tilt W m).map X) = ∫ y, g ⟪y,t⟫_ℝ ∂P.map Y
    rw [← integral_map hph.measurable.aemeasurable hg.aestronglyMeasurable,
      ← integral_map hph.measurable.aemeasurable hg.aestronglyMeasurable,heq]
  let D := (WithLp.equiv 2 (I → ℝ))
  have hD : Measurable D := (PiLp.continuous_equiv 2 (fun _ : I => ℝ)).measurable
  have heq := congrArg (Measure.map D) h
  rw [Measure.map_map hD hx,Measure.map_map hD hy] at heq
  exact heq

theorem finite_translation [Fintype I] (m : RealTorusL2) (f : I → RealTorusL2) :
    (tilt W m).map (observe W f) = P.map (translate W f m) := by
  let A (x : I → ℝ) (i : I) := x i + ⟪m,f i⟫_ℝ
  have ha : Measurable A := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).add_const _
  have h := congrArg (Measure.map A) (finite_weak W m f)
  rw [Measure.map_map ha (measurable_pi_lambda _ fun i =>
    (W.measurable_evaluate (f i)).sub_const _), Measure.map_map ha (observe_measurable W f)] at h
  simpa only [Function.comp_def,A,sub_add_cancel,observe,translate] using h

theorem translation (m : RealTorusL2) (f : I → RealTorusL2) :
    (tilt W m).map (observe W f) = P.map (translate W f m) := by
  have hx := observe_measurable W f
  have hy : Measurable (translate W f m) := (translate_measurable W f).comp
    (measurable_const.prodMk measurable_id)
  apply ext_of_generate_finite (measurableCylinders (fun _ : I => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨j,A,hA,rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (I → ℝ) → (j → ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : I)
    rw [cylinder,← Measure.map_apply hr hA,← Measure.map_apply hr hA,
      Measure.map_map hr hx,Measure.map_map hr hy]
    exact congrArg (fun M : Measure (j → ℝ) => M A)
      (finite_translation W m (fun i : j => f i))
  · rw [Measure.map_apply hx MeasurableSet.univ,Measure.map_apply hy MeasurableSet.univ]
    simp

end Critical.ScoreNoise
