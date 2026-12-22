import Critical.PivotShooting

/-! Linearity of the actual differential insertion in the principal
matrix. We prove it on the domain first, then pass to the bounded
two-resolvent operator. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotKineticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}


theorem symbol_shift (x v : State) (θ : ℝ) (k : Grid 4) :
    matrixSymbol (G (x+θ • v)) k - matrixSymbol 1 k =
      matrixSymbol (G x) k - matrixSymbol 1 k + θ*(matrixSymbol (G v) k - matrixSymbol 1 k) := by
  simp only [matrixSymbol,add_sub_add_left_eq_sub,matrixForm,← Finset.sum_sub_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [G,Matrix.of_apply,Prod.snd_add,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem kinetic_shift (x v : State) (θ : ℝ) (f : UnitTorusDomain) :
    kineticJet (x+θ • v) f = kineticJet x f + (θ:ℂ) • kineticJet v f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [map_add,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
    kineticJet_repr,kineticJet_repr,kineticJet_repr,symbol_shift,
    Complex.ofReal_add,Complex.ofReal_mul,smul_eq_mul]
  ring

namespace Gauge.Shot
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (t : Contact Z δ) (z : Z)

theorem insertion_shift (x v : State) (θ : ℝ) :
    insertion t z (x+θ • v) = insertion t z x + (θ:ℂ) • insertion t z v := by
  ext f : 1
  exact kinetic_shift x v θ (lift t z f)

theorem sandwich_shift (x v : State) (θ : ℝ) (D E : UnitTorusOperator) :
    sandwich t z (x+θ • v) (D+θ • E) = sandwich t z x D + θ • sandwich t z v E := by
  simp only [sandwich,insertion_shift,Complex.coe_smul,add_mul,smul_mul_assoc,
    add_add_add_comm (insertion t z x),mul_add,mul_smul_comm,smul_add]
  simp only [smul_comm θ (-(t.base^2)⁻¹)]

end Gauge.Shot
end Critical.Shield.Method.Vary
