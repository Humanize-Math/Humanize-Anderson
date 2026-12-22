import PaperAlignment.CommonPhiPriorProbe
import Critical.ScoreDiagonal

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorDomainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate

namespace PhiPlane
variable {α t : ℝ}

private theorem terminal_factor (ht : 0 < t) (ha : 0 < α) (k : Grid 4) :
    ‖((massiveFrequency 1 k * Real.exp (-(α*t*frequency k))) : ℝ)‖ ≤
      1 + (α*t)⁻¹ := by
  let r := α*t
  have hr : 0 < r := mul_pos ha ht
  have hf : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx : Real.exp (-(r*frequency k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hf))
  have hy : frequency k * Real.exp (-(r*frequency k)) ≤ r⁻¹ := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),le_inv_mul_iff₀ hr]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Real.norm_of_nonneg (mul_nonneg (massiveFrequency_pos zero_lt_one k).le (Real.exp_pos _).le)]
  change (1+frequency k) * Real.exp (-(r*frequency k)) ≤ 1 + r⁻¹
  rw [add_mul,one_mul]
  exact add_le_add hx hy

/-- The measured source can be any L² test. Positive heat time alone
places it in the common kinetic domain. -/
theorem terminal_in_domain (ht : 0 < t) (ha : 0 < α) (f : UnitTorusL2) :
    ∃ y : UnitTorusDomain, (y:UnitTorusL2) = terminalSmoothing α t ha.le ht f ∧
      ‖bareDomainOperator 1 y‖ ≤ (1+(α*t)⁻¹) * ‖f‖ := by
  let b (k : Grid 4) : ℂ := ↑(massiveFrequency 1 k * Real.exp (-(α*t*frequency k)))
  have hb (k) : ‖b k‖ ≤ 1+(α*t)⁻¹ := by
    unfold b
    rw [Complex.norm_real]
    exact terminal_factor ht ha k
  let T := torusFourierMultiplier (L:=1) b (by positivity) hb
  let y := Graph.ofSource (T f)
  have he : bareDomainOperator 1 y = T f := Graph.bare_ofSource _
  refine ⟨y,?_,?_⟩
  · apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (massiveFrequency_pos zero_lt_one k).ne')
    rw [← bareDomainOperator_repr,he]
    unfold T
    rw [torusFourierMultiplier_repr,terminalSmoothing_repr]
    unfold b
    rw [Complex.ofReal_mul,mul_assoc]
    rfl
  · rw [he]
    exact T.le_of_opNorm_le (torusFourierMultiplier_norm_le _ _ _) _

end PhiPlane
end Critical.Shield.Prescribed
