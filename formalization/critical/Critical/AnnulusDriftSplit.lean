import Critical.AnnulusPointColumn
import Critical.ContactFrozen


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularDriftSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)




open Shield.Method.Vary.Gauge.Shot
local notation "State" => Trajectory.Body
variable (z : Y)
local notation "X" => UnitTorus × UnitTorus

open Readout

def exchange : Op := a.a.L a.s - b.a.L b.s

theorem free_inverse_step (h : a.a = b.a) :
    b.a.shortGreen b.s - a.a.shortGreen a.s =
      a.a.shortGreen a.s * exchange a b * b.a.shortGreen b.s := by
  have he := inverse_step (H := b.a.L b.s - a.a.L a.s) a.frozen_free b.frozen_free
    (fun u => by
      rw [HeatSymbol.screened_apply,HeatSymbol.screened_apply,ContinuousLinearMap.sub_apply,h]
      abel)
  rw [←neg_inj,neg_sub,he,exchange,←neg_mul,←mul_neg,neg_sub]

theorem bridge_exchange (h : a.a = b.a) (f : UnitTorusL2) :
    bridge a b (exchange a b (b.a.shortGreen b.s f)) = f - bridge a b f := by
  have he : bridge a b * exchange a b * b.a.shortGreen b.s =
      exchange a b * a.a.shortGreen a.s := by
    change (1-exchange a b*a.a.shortGreen a.s) * exchange a b * b.a.shortGreen b.s = _
    rw [sub_mul,one_mul,sub_mul,mul_assoc (exchange a b) (a.a.shortGreen _),
      mul_assoc (exchange a b) (_ * _),←free_inverse_step a b h,
      ←mul_sub,sub_sub_cancel]
  rw [← ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply,he]
  change _ = f - (1-exchange a b*a.a.shortGreen a.s : Op) f
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_sub_cancel]

theorem old_resolvent (he : a.b.ref.D = b.b.ref.D) (f : UnitTorusL2) :
    a.G z f = b.a.shortGreen b.s (returned a b z f) +
      b.a.shortGreen b.s (b.field z (b.a.shortGreen b.s (returned a b z f))) := by
  have hu : b.G z (returned a b z f) = a.G z f := by
    rw [←lift_eq,returned_lift a b z he,lift_eq]
  have hg : b.G z - b.a.shortGreen b.s =
      b.a.shortGreen b.s * b.field z * b.a.shortGreen b.s :=
    Contact.screened_expansion b.frozen_free (b.inverse z) (b.screened_add z)
  have hc := DFunLike.congr_fun hg (returned a b z f)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,hu] at hc
  exact sub_eq_iff_eq_add'.mp hc

/-- All nonlinear terms use the physical field at the earlier time.
Changes of potential are isolated in the other summand. -/
theorem slip_split (he : a.b.ref.D = b.b.ref.D) (h : a.a = b.a) (x : UnitTorus) :
    slip a b z x =
      (bridge a b - 1 : Op) (b.field z (b.a.shortGreen b.s (returned a b z (pulse a x)))) -
      bridge a b ((a.b.V z - b.b.V z) (a.G z (pulse a x))) := by
  let f := pulse a x
  let U := returned a b z f
  let T := b.field z (b.a.shortGreen b.s U)
  have hh : bridge a b U = bridge a b (f - (((a.b.V z - b.b.V z) (a.G z f)) +
      exchange a b (a.G z f))) := rfl
  rw [map_sub,map_add] at hh
  have hs : bridge a b (exchange a b (a.G z f)) =
      (U - bridge a b U) + (T - bridge a b T) := by
    rw [old_resolvent a b z he f,map_add,map_add,
      bridge_exchange a b h,bridge_exchange a b h]
  rw [hs] at hh
  change U - bridge a b f = (bridge a b - 1 : Op) T -
    bridge a b ((a.b.V z - b.b.V z) (a.G z f))
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
  calc
    _ = U - bridge a b f + (bridge a b U - bridge a b U) := by abel
    _ = _ := by conv_lhs => arg 2; lhs; rw [hh]
                abel

end Critical.Tangent.Reading

