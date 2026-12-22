import PaperAlignment.CommonPhiLoss
import PaperAlignment.CommonPhiFourier

/-! Spectral realization and sharp operator bounds for the anisotropic
truncated heat. The clock of the heat kernel is t/n² with t=w². -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiOperatorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}


def mode (k : Grid 4) (x : X) := conj (torusOperatorModeFn 1 k (torusProjection4 1 x))

theorem mode_norm (k : Grid 4) (x : X) : ‖mode k x‖ = 1 := by
  rw [mode,projected,Complex.norm_exp]
  simp

theorem mode_continuous (k : Grid 4) : Continuous (mode k) := by
  unfold mode
  simp_rw [projected]
  unfold dot
  fun_prop

theorem mode_int {μ : Measure X} [IsFiniteMeasure μ] (k : Grid 4) :
    Integrable (mode k) μ :=
  (integrable_const (1:ℝ)).mono' (mode_continuous k).aestronglyMeasurable
    (.of_forall fun x => (mode_norm k x).le)

theorem weighted_integrable {μ : Measure X} [IsFiniteMeasure μ] (t : ℝ) (k : Grid 4) :
    Integrable (fun x => (weight t x:ℂ)*mode k x) μ := by
  refine (integrable_const (1:ℝ)).mono' ((Complex.continuous_ofReal.comp (weight_continuous t)).mul
    (mode_continuous k)).aestronglyMeasurable (.of_forall fun x => ?_)
  change ‖(weight t x:ℂ)*mode k x‖ ≤ 1
  rw [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (weight_bound t x).1]
  exact (weight_bound t x).2

def coefficient (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n) (k : Grid 4) :=
  ∫ x, (weight t x:ℂ)*mode k x ∂(basis hG).law (heatTime ht hn)

theorem coefficient_le (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n)
    (k : Grid 4) : ‖coefficient hG ht hn k‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (weighted_integrable (μ:=(basis hG).law (heatTime ht hn)) t k).norm
  refine (integral_mono hi (integrable_const (1:ℝ)) ?_).trans_eq ?_
  · intro x
    change ‖(weight t x:ℂ)*mode k x‖ ≤ 1
    rw [norm_mul,mode_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (weight_bound t x).1]
    exact (weight_bound t x).2
  simp

def operator (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n) : UnitTorusOperator :=
  torusFourierMultiplier _ zero_le_one (coefficient_le hG ht hn)

theorem contract (hG : matrixCube G (1/8)) (ht : 0 < t) (hn : 0 < n) :
    ‖operator hG ht hn‖ ≤ 1 := torusFourierMultiplier_norm_le _ _ _

theorem mode_error (hG : matrixCube G (1/8)) (ht : 0 < t) (hu : t ≤ 1) (hn : 0 < n)
    (k : Grid 4) :
    ‖(Real.exp (-(t/n^2)*(matrixSymbol G k-1)):ℂ) - coefficient hG ht hn k‖ ≤ loss n := by
  let b := basis hG
  let μ := b.law (heatTime ht hn)
  have he : (Real.exp (-(t/n^2)*(matrixSymbol G k-1)):ℂ) = ∫ x, mode k x ∂μ :=
    (b.characteristic (heatTime ht hn) k).symm
  rw [he,coefficient,← integral_sub (mode_int (μ:=μ) k) (weighted_integrable _ _)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hv (x : X) : ‖mode k x - (weight t x:ℂ)*mode k x‖ = 1 - weight t x := by
    rw [show mode k x - (weight t x:ℂ)*mode k x = ((1-weight t x:ℝ):ℂ)*mode k x by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul],norm_mul,mode_norm,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (unspent t x).1]
  simp_rw [hv]
  exact b.discarded hG ht hu hn

#print axioms mode_error
#print axioms contract
end Critical.Shield.Prescribed.Phi
