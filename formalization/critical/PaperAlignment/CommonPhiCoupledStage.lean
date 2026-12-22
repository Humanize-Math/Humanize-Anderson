import PaperAlignment.CommonPhiDelayedEnergy
import PaperAlignment.CommonPrescribedLevel
import PaperAlignment.CommonPrescribedStripMeasured

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoupledStageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The same sample and the same two matrices, using the original
insertion filter in every step. -/
def comparison : Plane a hₐ w := ⟨h.toPosition⟩

theorem same_kinetic (k : ℕ) :
    (h.comparison.stage k).ref.D = (h.stage k).ref.D := by
  obtain ⟨_,hg⟩ := h.allowed.symbol hₐ k
  obtain ⟨_,hf⟩ := h.allowed.phiSymbol hₐ k
  exact hg.trans hf.symm

def oldMedium (k : ℕ) (hk : k < a.grid.k) :
    Alarm.Medium (α₀) (h.stage k).ref (a.grid.t (k+1)) (δ₀) where
  U := h.comparison.phase k z
  symm := (h.comparison.stage k).symm z
  step := by
    rw [← h.same_kinetic k]
    exact Classical.choice (Alarm.stage (h.comparison.stage k) z (a.grid.pos _)
      (mul_pos (by norm_num) q.setup.pos) (h.comparison.decision_gap hk z))

def oldFace (hj : j < a.grid.k) :
    Exposure (Space Ω) hₐ (-a.grid.logPoint (j+1)) (δ₀) :=
  h.allowed.view hₐ hj.le (by rw [neg_neg]; exact a.grid.arc_right j)

theorem old_readout :
    (h.oldMedium z j hj).step.R = (h.oldFace hj).resolved z := by
  apply (h.oldMedium z j hj).step.eqn.unique
  have he : Screen.corr (α₀) (τ) = (α₀).L (-a.grid.logPoint (j+1)) := by
    have hu : time (-a.grid.logPoint (j+1)) = (τ) := by
      rw [a.grid.logPoint_time,min_eq_left hj]
    rw [← hu,time,Screen.corr_radius (α₀) (Real.exp_pos _),Real.log_exp,neg_neg]
  have hx : Local.op (α₀) ((h.comparison.stage j).A z) (τ) =
      (α₀).screened (-a.grid.logPoint (j+1)) ((h.comparison.stage j).A z) := by
    ext u : 1
    rw [Local.op_apply,he,screened_apply]
  have hi := (h.oldFace hj).inverse z
  change IsDomainInverse ((α₀).screened _ ((h.comparison.stage j).A z)) _ at hi
  rw [← hx,Sample.A,h.same_kinetic] at hi
  exact hi

def baseline (hj : j < a.grid.k) (z : ℕ → Ω) : UnitTorusOperator :=
  (h.oldFace hj).resolved (restore W z)

theorem baseline_strong : StronglyMeasurable (h.baseline hj) :=
  ((h.oldFace hj).strong (h.allowed.strong_pre hₐ j)).comp_measurable (restore_measurable W)

theorem baseline_bound (z : ℕ → Ω) : ‖h.baseline hj z‖ ≤ (τ)/(δ₀) := by
  unfold baseline
  rw [← h.old_readout hj]
  exact (h.oldMedium (restore W z) j hj).R_norm (mul_pos (by norm_num) q.setup.pos)

/-- The discrepancy consists exactly of the accumulated differences
of the two insertions, including their different detected masks. -/
def differenceAt (j : ℕ) (z : Space Ω) : UnitTorusOperator :=
  phiInsert a hₐ j (h.mask j z) - a.update j (h.comparison.mask j z)

theorem sum_discrepancy (k : ℕ) :
    h.phase k z - h.comparison.phase k z = ∑ i ∈ Finset.range k, h.differenceAt i z := by
  induction k with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    exact sub_self _
  | succ k ih =>
    rw [h.evolve, h.comparison.evolve, Finset.sum_range_succ,← ih,differenceAt]
    abel

end PhiPlane
end Critical.Shield.Prescribed
