import Critical.AnnulusRange
import FixedMass.PhysicalInitialLinearNoise

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularSampleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000

local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε)


def tests : C(UnitTorus,RealTorusL2) := ⟨φ.test hε,φ.continuous_test hε⟩

def smoothLinear : RealTorusL2 →ₗ[ℝ] C(UnitTorus,ℝ) where
  toFun m := ⟨fun x => ⟪m,φ.test hε x⟫_ℝ,continuous_const.inner (φ.continuous_test hε)⟩
  map_add' m n := ContinuousMap.ext fun _ => inner_add_left m n _
  map_smul' c m := ContinuousMap.ext fun _ => real_inner_smul_left m _ c

def smoothing : RealTorusL2 →L[ℝ] C(UnitTorus,ℝ) :=
  (smoothLinear φ hε).mkContinuous ‖tests φ hε‖ fun m => by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    change ‖⟪m,tests φ hε x⟫_ℝ‖ ≤ _
    rw [mul_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((tests φ hε).norm_coe_le_norm x) (norm_nonneg m))

theorem smoothing_norm : ‖smoothing φ hε‖ ≤ ‖tests φ hε‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (tests φ hε))
  intro m
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  change ‖⟪m,tests φ hε x⟫_ℝ‖ ≤ _
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((tests φ hε).norm_coe_le_norm x) (norm_nonneg m))

def realSample (ε : ℝ) (z : Ω) : C(UnitTorus,ℝ) :=
  ⟨fun x => (φ.sample W ε z x).re,Complex.continuous_re.comp (φ.sample W ε z).continuous⟩

omit [IsProbabilityMeasure P] in
theorem realSample_measurable (ε : ℝ) : Measurable (realSample W φ ε) :=
  Shield.measurable_field _ fun x =>
    Complex.continuous_re.measurable.comp
      ((continuous_eval_const x).measurable.comp (φ.measurable_sample W ε))

include hε in
theorem realSample_two : MemLp (realSample W φ ε) 2 P := by
  have hm : AEStronglyMeasurable (realSample W φ ε) P := (realSample_measurable W φ ε).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine (φ.integrable_one_add_sample_norm_pow W hε 2).mono' (((realSample_measurable W φ ε).norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine le_add_of_nonneg_of_le zero_le_one ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans ((φ.sample W ε z).norm_coe_le_norm x)

def sampleNoise : LinearNoise W (realSample W φ ε) (smoothing φ hε) where
  measured := realSample_measurable W φ ε
  code i := ContinuousMap.evalCLM ℝ (denseSeq UnitTorus i)
  embedding := ScoreNoise.embedding
  f i := φ.test hε (denseSeq UnitTorus i)
  shift _ _ := rfl
  observed i := by
    let x := denseSeq UnitTorus i
    filter_upwards [φ.sample_ae W hε x] with z hz
    change φ.sample W ε z x = (W.evaluate (φ.test hε x) z : ℂ) at hz
    exact congrArg Complex.re hz

theorem sample_rich : Rich (P.map (LinearNoise.restrict (smoothing φ hε) ∘ realSample W φ ε)) := by
  letI : BorelSpace (LinearNoise.space (smoothing φ hε)) := Subtype.borelSpace _
  letI : SecondCountableTopology (LinearNoise.space (smoothing φ hε)) :=
    (show Topology.IsInducing (fun x : LinearNoise.space (smoothing φ hε) => x.val) from
      ⟨rfl⟩).secondCountableTopology
  exact ((sampleNoise W φ hε).restricted (realSample_two W φ hε)).rich (LinearNoise.reduced_dense _)

end Critical.Tangent.Cylindrical
