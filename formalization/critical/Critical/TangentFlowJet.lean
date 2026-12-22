import Critical.TangentFlowWave
import Critical.MeterAffine


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowJetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

/-! Control of the unbounded kinetic variation on the moving wave.
Its regular part is a fixed bounded ratio multiplier acting on
the complement of the heat kernel. -/

variable (a) (v : State)

def kineticRate (k : I) := matrixSymbol (G v) k - matrixSymbol 1 k

theorem relative_rate (k : I) : ‖((kineticRate v k / a.ω k : ℝ):ℂ)‖ ≤ 8*‖kinetic v‖ := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (a.pos k),div_le_iff₀ (a.pos k)]
  unfold kineticRate
  refine (matrixSymbol_change (norm_nonneg _) (cube v le_rfl) k).trans ?_
  have h₁ : frequency k ≤ 2*a.ω k := (le_add_of_nonneg_left zero_le_one).trans (a.lower k)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg (kinetic v))
  linarith only [h₂,norm_nonneg (kinetic v)]

def fraction : Op := torusFourierMultiplier _ (by positivity : 0 ≤ 8*‖kinetic v‖)
  (relative_rate a v)

theorem fraction_norm : ‖fraction a v‖ ≤ 8*‖kinetic v‖ := torusFourierMultiplier_norm_le _ _ _

def gradient (t : ℝ) (V : Op) (j : I) : H :=
  (kineticRate v j:ℂ) • e j +
    fraction a v (V (e j) - heat a (radiusTime t) (V (e j)))

theorem gradient_repr (t : ℝ) (V : Op) (j k : I) :
    (torusOperatorFourierBasis 1).repr (gradient a v t V j) k =
      (kineticRate v k:ℂ) * (torusOperatorFourierBasis 1).repr (liftWave a t V (e j)) k := by
  have hx : (kineticRate v j:ℂ) * (torusOperatorFourierBasis 1).repr (e j) k = (kineticRate v k:ℂ) * (torusOperatorFourierBasis 1).repr (e j) k := by
    rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      orthonormal_iff_ite.mp (torusOperatorMode_orthonormal 1)]
    by_cases h : k = j
    · subst k
      rfl
    simp [h]
  rw [gradient,liftWave,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_add,map_add,lp.coeFn_add,lp.coeFn_add,
    Pi.add_apply,Pi.add_apply,green_repr a (pos _),map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,hx,fraction,torusFourierMultiplier_repr,map_sub,lp.coeFn_sub,Pi.sub_apply,
    heat_repr a (pos _),cutoffGreenSymbol]
  simp only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem gradient_symmetric (t s : ℝ) (U V : Op) (i j : I) :
    ⟪liftWave a t U (e i),gradient a v s V j⟫_ℂ =
      ⟪gradient a v t U i,liftWave a s V (e j)⟫_ℂ := by
  rw [← (torusOperatorFourierBasis 1).repr.inner_map_map (liftWave a t U (e i)),← (torusOperatorFourierBasis 1).repr.inner_map_map (gradient a v t U i),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  simp only [gradient_repr,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem gradient_action (t : ℝ) (V : Op) (j : I) (u : UnitTorusDomain)
    (hu : (u:H) = liftWave a t V (e j)) :
    gradient a v t V j = kineticJet v u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [gradient_repr,kineticJet_repr,hu,kineticRate]


end Critical.Tangent.Cubic
