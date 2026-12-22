import PaperAlignment.CommonPhiCoupledReadout

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoupledScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem energy_variation (t : ℝ) (x D : UnitTorusL2) (R S : UnitTorusOperator) :
    |energyColumn t x D R - energyColumn t x D S| ≤ |t| * ‖D‖*‖R D - S D‖ := by
  rw [energyColumn,energyColumn,← mul_sub,← Complex.sub_re,← inner_sub_left,
    sub_sub_sub_cancel_right, abs_mul, mul_assoc, mul_comm ‖D‖]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
    (abs_nonneg _)

theorem size_variation {R S : UnitTorusOperator} {C : ℝ} (D : UnitTorusL2)
    (hR : ‖R‖ ≤ C) (hS : ‖S‖ ≤ C) :
    |sizeColumn D R - sizeColumn D S| ≤ 2*C*‖D‖ * ‖R D - S D‖ := by
  rw [sizeColumn,sizeColumn, sq_sub_sq, abs_mul, abs_of_nonneg
    (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hr := (R.le_opNorm D).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have hs := (S.le_opNorm D).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
  exact mul_le_mul (by linarith only [hr,hs]) (abs_norm_sub_norm_le _ _) (abs_nonneg _)
    (by have := (norm_nonneg _).trans hR; positivity)

def columnPrice (t δ : ℝ) (D : UnitTorusL2) :=
  ((|t|+2*(t/δ))*‖D‖)*(t/δ)

def filterError (hj : j < a.grid.k) (D : UnitTorusL2) (z : ℕ → Ω) :=
  columnPrice (τ) (δ₀) D * ‖h.sourceError hj D z‖

theorem scalar_comparison (x : UnitTorusDomain) (z : ℕ → Ω) :
    let D := Alarm.diagonal (α₀) (h.stage j).ref (τ) x
    let R := h.inverseAt hj z
    let S := h.baseline hj z
    |energyColumn (τ) x D R - energyColumn (τ) x D S| +
      |sizeColumn D R - sizeColumn D S| ≤ h.filterError hj D z := by
  intro D R S
  have hc := add_le_add (energy_variation (τ) x D R S) (size_variation (R:=R) (S:=S) D
    (h.inverseAt_bound hj z) (h.baseline_bound hj z))
  rw [← add_mul,← add_mul] at hc
  refine hc.trans ?_
  unfold filterError columnPrice
  rw [mul_assoc ((_+_)*‖D‖)]
  have ht := a.grid.pos (j+1)
  have hd := q.setup.pos
  exact mul_le_mul_of_nonneg_left (h.coupled_bound hj x z) (by positivity)

theorem filterError_measurable (D : UnitTorusL2) :
    Measurable (h.filterError hj D) := by
  have hv : StronglyMeasurable (h.phase j - h.comparison.phase j) :=
    (h.allowed.phiStrongPre hₐ j).sub (h.allowed.strong_pre hₐ j)
  have hr := (hv.comp_measurable (restore_measurable W)).prodMk (h.baseline_strong hj)
  have hc : Continuous (fun p : UnitTorusOperator × UnitTorusOperator =>
      columnPrice (τ) (δ₀) D * ‖p.1 (p.2 D)‖) :=
    continuous_const.mul (continuous_fst.clm_apply
      (continuous_snd.clm_apply continuous_const)).norm
  unfold filterError
  simp_rw [h.sourceError_eq]
  exact (hc.comp_stronglyMeasurable hr).measurable

end PhiPlane
end Critical.Shield.Prescribed
