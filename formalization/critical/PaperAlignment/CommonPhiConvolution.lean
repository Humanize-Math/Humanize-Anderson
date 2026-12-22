import PaperAlignment.CommonPhiOperator

/-! The truncated Fourier operator is convolution against the
radially truncated heat measure on the physical torus. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiConvolutionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

local instance commonPhiConvolutionSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Stay Stay.Source

def shift (f : UnitTorusL2) (x : X) := torusTranslationIsometry (torusProjection4 1 x) f
def shiftCut (t : ℝ) (f : UnitTorusL2) (x : X) := (weight t x:ℂ) • shift f x

theorem shift_measurable (f : UnitTorusL2) : Measurable (shift f) := by
  refine measurable_by_fourier _ fun k => ?_
  simp only [shift,repr_shift]
  exact measurable_const.mul (mode_continuous k).measurable

theorem shiftCut_integrable {μ : Measure X} [IsFiniteMeasure μ] (t : ℝ) (f : UnitTorusL2) :
    Integrable (shiftCut t f) μ := by
  have hm : Measurable (shiftCut t f) :=
    (Complex.continuous_ofReal.comp (weight_continuous t)).measurable.smul (shift_measurable f)
  refine (integrable_const ‖f‖).mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [shiftCut,norm_smul,Complex.norm_real,Real.norm_of_nonneg (weight_bound t x).1,
    shift,LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound t x).2

theorem convolution (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n) (f : UnitTorusL2) :
    operator hG ht hn f =
      ∫ x, (weight t x:ℂ) • torusTranslationIsometry (torusProjection4 1 x) f
        ∂(basis hG).law (heatTime ht hn) := by
  let μ := (basis hG).law (heatTime ht hn)
  have hi := shiftCut_integrable (μ:=μ) t f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [operator,torusFourierMultiplier_repr,coefficient]
  change _ = (torusOperatorFourierBasis 1).repr (∫ x, shiftCut t f x ∂μ) k
  rw [show (torusOperatorFourierBasis 1).repr (∫ x, shiftCut t f x ∂μ) k =
      ∫ x, (torusOperatorFourierBasis 1).repr (shiftCut t f x) k ∂μ by
        simp only [HilbertBasis.repr_apply_apply,integral_inner hi],← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [shiftCut,shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,repr_shift,mode]
  ring

#print axioms convolution
end Critical.Shield.Prescribed.Phi
