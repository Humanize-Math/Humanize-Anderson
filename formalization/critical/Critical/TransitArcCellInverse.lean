import Critical.FastControl
import Critical.FastMetricJet
import Critical.TransitArcCellDelta

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 540000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance cellInverseSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open scoped NNReal
open Shield.VaryMatrix
variable {b : ℝ → Modes.Sample Ω} {J C r u : ℝ}


local instance cellInverseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {e : Modes.Sample Ω} {F ρ : ℝ} {G H : Modes.KineticMatrix}
open Trajectory.FirstContact.Outer.Residual

theorem reaction_two_rates (hd : Secure d t a M) (he : Secure e t a M)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hb : ∀ z, ‖e.V z‖ ≤ J) (hv : ∀ z, ‖d.V z-e.V z‖ ≤ C)
    (hG : Modes.matrixCube G (1/8)) (hH : Modes.matrixCube H (1/8))
    (hD : d.ref.D = (Modes.matrixKinetic G hG).D)
    (hE : e.ref.D = (Modes.matrixKinetic H hH).D)
    (hm : ∀ i j, |G i j - H i j| ≤ F) (z : Ω) :
    ‖reaction e t a z - reaction d t a z‖ ≤ M*(8*F*(1+J*M)+C*M) := by
  have hM := he.amount
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let R := reaction d t a z
  let S := reaction e t a z
  let L := screen t a
  let v : UnitTorusDomain := ⟨S f,(he.solve z).1.inDomain f⟩
  let y := Modes.matrixHeat _ (Trajectory.Body.cube (0,0,a) he.small)
  let p := -Real.log (Real.sqrt t)
  have heq : L = y.L p := screen_eq he.positive he.small
  have H₀ : e.ref.D v + (e.V z (S f) + L (S f)) = f := by
    rw [← add_assoc]
    exact (he.solve z).1.apply_inverse f
  have hS : ‖S f‖ ≤ M*‖f‖ := (S.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (he.solve z).2 (norm_nonneg _))
  have hs₁ : y.screened p (Modes.matrixKinetic H hH).D v = f - e.V z (S f) := by
    rw [RealAxis.HeatSymbol.screened_apply,← hE,← heq]
    apply eq_sub_of_add_eq
    rw [add_right_comm,add_assoc]
    exact H₀
  have hs₂ : ‖y.screened p (Modes.matrixKinetic H hH).D v‖ ≤ (1+J*M)*‖f‖ := by
    rw [hs₁,add_mul,one_mul,mul_assoc]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (((e.V z).le_opNorm _).trans
      (mul_le_mul (hb z) hS (norm_nonneg _) hJ)))
  let w := addBounded (d.A z) L v - f
  have hw : w = (y.screened p (Modes.matrixKinetic G hG).D v -
      y.screened p (Modes.matrixKinetic H hH).D v) + (d.V z - e.V z) (S f) := by
    rw [hs₁,RealAxis.HeatSymbol.screened_apply,← heq,← hD,ContinuousLinearMap.sub_apply]
    change d.ref.D v + d.V z (S f) + L (S f) - f =
      d.ref.D v + L (S f) - (f-e.V z (S f)) + (d.V z (S f)-e.V z (S f))
    abel
  have hw' : ‖w‖ ≤ (8*F*(1+J*M)+C*M)*‖f‖ := by
    rw [hw]
    exact (norm_add_le _ _).trans ((add_le_add
      ((screened_change hG hH hF hm p (Or.inl (rfl : y = y)) v).trans
        (mul_le_mul_of_nonneg_left hs₂ (by positivity)))
      (((d.V z-e.V z).le_opNorm _).trans (mul_le_mul (hv z) hS (norm_nonneg _) hC))).trans_eq
      (by ring))
  have hz : S f - R f = R w := by
    unfold w
    rw [map_sub]
    exact congrArg (· - R f) ((hd.solve z).1.inverse_apply v).symm
  change ‖S f - R f‖ ≤ _
  rw [hz,mul_assoc]
  exact (R.le_of_opNorm_le (hd.solve z).2 _).trans
    (mul_le_mul_of_nonneg_left hw' hM.le)

theorem reaction_link (hd : Secure d t a M) : CellLink (reaction d t a) M :=
  CellLink.of_meas hd.measurable hd.amount.le (fun z => (hd.solve z).2)

theorem jet_link (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (v : Coordinates.Kinetic) :
    ‖screenJet t a v‖ ≤ 128*‖v‖/t := by
  let ψ := slopeAt t a v
  have hb (k : Grid 4) : ‖(ψ k:ℂ)‖ ≤ 128*‖v‖/t := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    have he : freeHeatSymbol (t/4) (massiveFrequency 1 k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (massiveFrequency_pos zero_lt_one k).le)
    refine (slopeAt_bound ht ha _ k).trans ?_
    unfold cap
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (by positivity : 0 ≤ 16/t) he) (by positivity)).trans_eq (by ring)
  have hd := torusFourierMultiplier_norm_le (L := 1) _ (by positivity) hb
  refine le_trans (le_of_eq (congrArg norm ?_)) hd
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [screenJet,harmonics_repr (slopeAt_sum ht ha _),torusFourierMultiplier_repr]

end Critical.LinearFlow.Meter
