import PaperAlignment.CommonPhiCoupledStage

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoupledReadoutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 145000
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
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

/-- The filter discrepancy is evaluated on only the baseline solution.
The left factor is controlled by the verified new gap. -/
def sourceError (hj : j < a.grid.k) (D : UnitTorusL2) (z : ℕ → Ω) : UnitTorusL2 :=
  (∑ i ∈ Finset.range j, h.differenceAt i (restore W z)) (h.baseline hj z D)

theorem sourceError_eq (D : UnitTorusL2) (z : ℕ → Ω) :
    h.sourceError hj D z =
      (h.phase j (restore W z) - h.comparison.phase j (restore W z)) (h.baseline hj z D) := by
  exact congrArg (fun V : UnitTorusOperator => V (h.baseline hj z D))
    (h.sum_discrepancy (restore W z) j).symm

private theorem perturbed_column {α : RealAxis.HeatSymbol} {d : Kinetic} {t δ : ℝ}
    (p f : Medium α d t δ) (x : UnitTorusDomain) :
    let Y := Alarm.diagonal α d t x
    f.step.R Y - p.step.R Y = - f.step.R ((f.U - p.U) (p.step.R Y)) := by
  intro Y
  have ht := p.perturb f x
  rw [← neg_sub f.U p.U,ContinuousLinearMap.neg_apply,map_neg,sub_neg_eq_add,p.solve,f.solve] at ht
  change p.step.R Y = f.step.R Y + f.step.R ((f.U - p.U) (p.step.R Y)) at ht
  refine (congrArg (f.step.R Y - ·) ht).trans ?_
  rw [← sub_sub, sub_self, zero_sub]

private theorem perturbed_eq {α : RealAxis.HeatSymbol} {d : Kinetic} {t δ : ℝ}
    (p f : Medium α d t δ) (x : UnitTorusDomain) {R S : UnitTorusOperator}
    (hr : f.step.R = R) (hs : p.step.R = S) {Z : UnitTorusL2}
    (hz : Z = (f.U-p.U) (S (Alarm.diagonal α d t x))) :
    R (Alarm.diagonal α d t x) - S (Alarm.diagonal α d t x) = -R Z := by
  rw [hz,← hr,← hs]
  exact perturbed_column p f x

theorem coupled_identity (x : UnitTorusDomain) (z : ℕ → Ω) :
    let D := Alarm.diagonal (α₀) (h.stage j).ref (τ) x
    h.inverseAt hj z D - h.baseline hj z D = - h.inverseAt hj z (h.sourceError hj D z) := by
  intro D
  exact perturbed_eq (h.oldMedium (restore W z) j hj) (h.medium (restore W z) j hj) x
    (R:=h.inverseAt hj z) (S:=h.baseline hj z)
    (h.medium_readout hj (restore W z)) (h.old_readout hj (restore W z))
    (h.sourceError_eq hj D z)

theorem coupled_bound (x : UnitTorusDomain) (z : ℕ → Ω) :
    let D := Alarm.diagonal (α₀) (h.stage j).ref (τ) x
    ‖h.inverseAt hj z D - h.baseline hj z D‖ ≤ (τ)/(δ₀)*‖h.sourceError hj D z‖ := by
  intro D
  have hi := congrArg norm (h.coupled_identity hj x z)
  rw [norm_neg] at hi
  refine hi.trans_le ?_
  exact ((h.inverseAt hj z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.inverseAt_bound hj z) (norm_nonneg _))

end PhiPlane
end Critical.Shield.Prescribed
