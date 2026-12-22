import Critical.TransitArcCellMultiplier
import Critical.TransitArcCellShift
import Critical.TransitArcCellTransport

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellResponseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcCellResponseSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {L : Coordinates.Kinetic}

theorem screenStep_identity (hd : Secure d t a M) (he : Secure d t (a + h • L) M)
    (z : Ω) :
    let S := reaction d t a z
    let T := reaction d t (a + h • L) z
    ((h⁻¹:ℝ):ℂ) • (S - T) = T * (screenStep t a L h * S) := by
  intro S T
  ext u : 1
  let A := addBounded (d.A z) (screen t (a + h • L))
  let v : UnitTorusDomain := ⟨S u,(hd.solve z).1.inDomain u⟩
  have ha : A v = u + (screen t (a + h • L)-screen t a) (S u) := by
    have hu : d.A z v + screen t a (S u) = u := (hd.solve z).1.apply_inverse u
    change d.A z v + screen t (a + h • L) (S u) = _
    rw [ContinuousLinearMap.sub_apply]
    conv_rhs =>
      lhs
      rw [← hu]
    rw [add_assoc,← add_sub_assoc (screen t a (S u)),add_comm (screen t a (S u)),
      add_sub_cancel_right]
  have hx : T (A v) = S u := (he.solve z).1.inverse_apply v
  rw [ha,map_add] at hx
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,sub_eq_iff_eq_add'.mpr hx.symm,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,screenStep,
    ContinuousLinearMap.smul_apply,map_smul]

theorem screenStep_triple {R Q S : Op} {A B C : ℝ} (ha : ‖R‖ ≤ A)
    (hb : ‖Q‖ ≤ B) (hc : ‖S‖ ≤ C) :
    ‖R*(Q*S)‖ ≤ A*(B*C) :=
  (norm_mul_le _ _).trans (mul_le_mul ha ((norm_mul_le _ _).trans
    (mul_le_mul hb hc (norm_nonneg _) ((norm_nonneg _).trans hb)))
    (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem screenStep_price {R S U V : Op} (ht : 0 < t) (hh : 0 < h)
    (hr : ‖R‖ ≤ 4*t) (hs : ‖S‖ ≤ 4*t)
    (hu : ‖U‖ ≤ 256/t) (hv : ‖U-V‖ ≤ 4096/t*h)
    (he : ((h⁻¹:ℝ):ℂ) • (R-S) = S*(U*R)) :
    ‖R*(V*R) - ((h⁻¹:ℝ):ℂ) • (R-S)‖ ≤ 4259840*t*h := by
  have hd : ‖R-S‖ ≤ h*(4*t*(256/t*(4*t))) := by
    have hb := screenStep_triple hs hu hr
    rw [← he,norm_smul ((h⁻¹:ℝ):ℂ) (R-S),Complex.norm_real,Real.norm_eq_abs,abs_inv,abs_of_pos hh,
      inv_mul_le_iff₀ hh] at hb
    exact hb
  have ha : R*(V*R)-S*(U*R) = R*((V-U)*R)+(R-S)*(U*R) := by
    rw [sub_mul,mul_sub,sub_mul,sub_add_sub_cancel]
  rw [he,ha]
  rw [norm_sub_rev] at hv
  refine (norm_add_le _ _).trans ((add_le_add (screenStep_triple hr hv hr)
    (screenStep_triple hd hu hr)).trans_eq ?_)
  field_simp; ring

end Critical.LinearFlow.Meter
