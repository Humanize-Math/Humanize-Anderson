import Critical.TangentFlowGuardCap


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowGuardRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Even

theorem unsafe_price {A η R L Y : ℝ} (hA : 0 < A) (hQ : 20 ≤ Real.exp A)
    (he : 0 ≤ η) (hu : R ≤ Real.exp (-(110+2*η)*A)) (hL : 0 ≤ L)
    (hv : Y ≤ Real.exp (13*A)*L) :
    Real.sqrt R*(Real.exp A^10*Y+Real.exp A^2*(Real.exp ((η+27)*A)*L)) ≤
      Real.exp (-25*A)*L := by
  have hh : Real.sqrt R ≤ Real.exp (-(55+η)*A) :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hu.trans_eq
      (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)⟩
  have hc : Real.exp A^10*(Real.exp (13*A)*L) ≤
      Real.exp A^2*(Real.exp ((η+27)*A)*L) := by
    rw [← mul_assoc,← mul_assoc (Real.exp A ^ 2),← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ hL
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [hA,mul_nonneg he hA.le]
  refine (mul_le_mul_of_nonneg_left (add_le_add 
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans hc) (le_refl (Real.exp A^2*(Real.exp ((η+27)*A)*L)))) (Real.sqrt_nonneg R)).trans ?_
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [← two_mul,← mul_assoc, mul_comm _ 2]
  refine (mul_le_mul_of_nonneg_right (show 2*Real.exp (-(55+η)*A) ≤
    Real.exp A*Real.exp (-(55+η)*A) from mul_le_mul_of_nonneg_right
      (by linarith only [hQ]) (Real.exp_pos _).le) (by positivity)).trans_eq ?_
  rw [← mul_assoc (Real.exp A ^ 2),← mul_assoc,← Real.exp_nat_mul,
    ← Real.exp_add,← Real.exp_add,← Real.exp_add]
  push_cast
  ring_nf

variable [IsProbabilityMeasure μ] {U M : Ω → Op} {A η L : ℝ} {v : State}
  {E F : Set Ω}

theorem ColumnBounds.exception (h : ColumnBounds a t U (Real.exp A))
    (ha : Active a t U) (hA : 0 < A) (he : 0 ≤ η)
    (hf : MeasurableSet F) (hu : μ.real Fᶜ ≤ Real.exp (-(110+2*η)*A))
    (hL : 0 ≤ L) (hv : ‖kinetic v‖ ≤ Real.exp (13*A)*L)
    (hb : Bound μ 2 (E.indicator M) (Real.exp ((η+27)*A)*L)) (i j : I) :
    Capped μ 1 (Fᶜ.indicator (readings a U v E M t i j).tangent)
      (Real.exp (-25*A)*L*spread (radiusTime t) i j) := by
  refine (discarded_cost (h.capped ha hb v i j) hf.compl).mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (unsafe_price hA h.large he hu hL hv)
    (mul_nonneg (planeFee_pos (pos t).le i).le (planeFee_pos (pos t).le j).le)

end Critical.Tangent.Cubic
