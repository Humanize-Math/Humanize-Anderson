import PaperAlignment.CommonPrescribedCoordinate
import PaperAlignment.MassInput
import Critical.StripObserve

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance paperParametersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}
local notation "μ" => Method.supply P

open Trajectory.Chart (entries)
variable {M D : KineticMatrix} {c g Q : ℝ} {i : Cutoff}

/-- Equation (pars). The stored coordinates subtract I before taking the ten entries. -/
def dPaper (M : KineticMatrix) : ℝ := (2*Real.pi^2)⁻¹ / Real.sqrt M.det

def yPaper (M : KineticMatrix) (Q : ℝ) : ℝ := (dPaper M * Q)⁻¹

theorem clock_formula (x : State) : clock x = yPaper (G x) (x.2.1^2) := by
  unfold clock yPaper dPaper
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem center_formula (h : ∀ a b, M a b = M b a) :
    G (center i c M) = M ∧ kinetic (center i c M) = entries M ∧
    clock (center i c M) = yPaper M i.variance ∧
    couplingClock (clock (center i c M)) =
      yPaper M i.variance - (21/32)*Real.log (yPaper M i.variance) := by
  have he : clock (center i c M) = yPaper M i.variance := by
    rw [clock_formula,center_matrix h]
    rfl
  exact ⟨center_matrix h,rfl,he,congrArg couplingClock he⟩

theorem kinetic_cube_iff {x : State} {r : ℝ} :
    ‖kinetic x‖ ≤ r ↔ matrixCube (G x) r := by
  refine ⟨cube x,?_⟩
  intro h
  rw [← entries_G,pi_norm_le_iff_of_nonempty]
  intro k
  rw [entries,Real.norm_eq_abs]
  exact h _ _

theorem kinetic_max_iff {x z : State} {r : ℝ} :
    ‖kinetic x - kinetic z‖ ≤ r ↔ ∀ i j, |G x i j-G z i j| ≤ r := by
  constructor
  · intro h i j
    have hh := (norm_le_pi_norm (kinetic x - kinetic z) (Trajectory.Body.index i j)).trans h
    rw [G,G,Matrix.of_apply,Matrix.of_apply,add_sub_add_left_eq_sub]
    rw [Pi.sub_apply,Real.norm_eq_abs] at hh
    exact hh
  intro h
  rw [← entries_G,← entries_G,pi_norm_le_iff_of_nonempty]
  intro k
  rw [Pi.sub_apply,entries,entries,sub_sub_sub_cancel_right,Real.norm_eq_abs]
  exact h _ _

theorem center_range_iff (h : ∀ a b, M a b = M b a) :
    Gauge.CouplingMatrix β i.length (center i c M) ↔
      |yPaper M i.variance / i.length-1| ≤ 2*β/1000 ∧ matrixCube M (1/Real.sqrt i.length) := by
  have hg : 0 < (center i c M).2.1 :=
    div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  rw [Gauge.CouplingMatrix,and_iff_right hg,(center_formula (c:=c) h).2.2.1,
    kinetic_cube_iff,center_matrix h]

#print axioms center_range_iff
end Critical.Shield.Prescribed
