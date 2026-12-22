import PaperAlignment.CommonPhiPriorStopped
import PaperAlignment.CommonPhiReplay

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorReadoutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}



def preFace (hj : j < a.grid.k) :
    Exposure (Space Ω) hₐ (-a.grid.logPoint (j+1)) (δ₀) :=
  h.allowed.phiView hₐ hj.le (by rw [neg_neg]; exact a.grid.arc_right j)

theorem medium_readout :
    (h.medium z j hj).step.R = (h.preFace hj).resolved z := by
  apply (h.medium z j hj).step.eqn.unique
  change IsDomainInverse (Local.op (α₀) ((h.stage j).A z) (τ)) ((h.preFace hj).resolved z)
  have he : Screen.corr (α₀) (τ) = (α₀).L (-a.grid.logPoint (j+1)) := by
    have hu : time (-a.grid.logPoint (j+1)) = (τ) := by
      rw [a.grid.logPoint_time,min_eq_left hj]
    rw [← hu,time,Screen.corr_radius (α₀) (Real.exp_pos _),Real.log_exp,neg_neg]
  have hx : Local.op (α₀) ((h.stage j).A z) (τ) =
      (α₀).screened (-a.grid.logPoint (j+1)) ((h.stage j).A z) := by
    ext u : 1
    rw [Local.op_apply,he,screened_apply]
  rw [hx]
  exact (h.preFace hj).inverse z

theorem medium_strong :
    StronglyMeasurable (fun z => (h.medium z j hj).step.R) := by
  simp_rw [h.medium_readout hj]
  exact (h.preFace hj).strong (h.allowed.phiStrongPre hₐ j)

theorem equal_medium {z z' : Space Ω} (he : h.phase j z = h.phase j z') :
    (h.medium z j hj).step.R = (h.medium z' j hj).step.R := by
  apply (h.medium z j hj).step.eqn.unique
  change IsDomainInverse (Local.op (α₀) ((h.stage j).A z) (τ)) ((h.medium z' j hj).step.R)
  have hu : (h.stage j).A z = (h.stage j).A z' := by
    change (h.stage j).V z = (h.stage j).V z' at he
    rw [Sample.A,Sample.A,he]
  rw [hu]
  exact (h.medium z' j hj).step.eqn

end PhiPlane
end Critical.Shield.Prescribed
