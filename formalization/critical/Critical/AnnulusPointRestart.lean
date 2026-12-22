import Critical.AnnulusPointMove
import Critical.TransitPointReplay


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularPointRestartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2



open Shield.Method.Vary.Gauge.Shot
local notation "State" => Trajectory.Body
variable (z : Y)
local notation "X" => UnitTorus × UnitTorus

def pulse (x : UnitTorus) := physicalHeatVector (L:=1) (show 0 < a.S / 16 by
  have := a.positive
  positivity) x

def slip (x : UnitTorus) :=
  returned a b z (pulse a x) - bridge a b (pulse a x)

def drift (T : Op) (x : X) :=
  ((a.S^3 * (b.base / a.base)^2:ℝ):ℂ) * (
    ⟪slip a b z x.1,T (returned a b z (pulse a x.2))⟫_ℂ +
    ⟪bridge a b (pulse a x.1),T (slip a b z x.2)⟫_ℂ)

def jump (D : Op) (x : X) :=
  ((a.S^3 / a.base^2:ℝ):ℂ) * ⟪a.G z (pulse a x.1),D (a.G z (pulse a x.2))⟫_ℂ

theorem report_sub (ht : 0 < t) (T U : Op) (x : X) :
    report ht (T-U) x = report ht T x - report ht U x := by
  simp only [report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub]

theorem slip_eq (x : UnitTorus) :
    slip a b z x =
      -((a.b.V z - b.b.V z) (a.G z (pulse a x))) -
      (a.a.L a.s - b.a.L b.s) ((a.G z - a.a.shortGreen a.s) (pulse a x)) := by
  rw [slip,returned,bridge,Shield.Method.Vary.Gauge.Shot.increment]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,map_sub]
  abel

theorem report_pulse (T : Op) (x : X) :
    report a.positive T x = ((a.S^3:ℝ):ℂ) * ⟪pulse a x.1,T (pulse a x.2)⟫_ℂ := rfl

theorem slip_entry (T : Op) (x : X) :
    drift a b z T x =
      ((a.S^3:ℝ):ℂ) * ((((b.base/a.base)^2:ℝ):ℂ) *
        (⟪returned a b z (pulse a x.1),T (returned a b z (pulse a x.2))⟫_ℂ -
         ⟪bridge a b (pulse a x.1),T (bridge a b (pulse a x.2))⟫_ℂ)) := by
  rw [drift,slip,slip,inner_sub_left,map_sub,inner_sub_right,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 140000 in
theorem entry_restart (he : a.b.ref.D = b.b.ref.D) (ha : a.a = b.a)
    (v : State) (V U : Op) (x : X) :
    report a.positive (sandwich a z v V) x =
      report a.positive (carry a b (sandwich b z v U)) x +
        drift a b z (sandwich b z v U) x - jump a z (V-U) x := by
  let T := sandwich b z v U
  let L := ((a.base^2:ℝ):ℂ)
  have hl : L ≠ 0 := Complex.ofReal_ne_zero.mpr (sq_pos_of_pos a.base_pos).ne'
  let u := pulse a x.1
  let w := pulse a x.2
  have hr := restart a b z he v V U u w
  have hh : ⟪u,sandwich a z v V w⟫_ℂ =
      (((b.base/a.base)^2:ℝ):ℂ) * ⟪returned a b z u,T (returned a b z w)⟫_ℂ -
      ⟪a.G z u,(V-U) (a.G z w)⟫_ℂ/L := by
    rw [div_pow,Complex.ofReal_div,div_mul_eq_mul_div,←sub_div]
    exact (eq_div_iff hl).mpr ((mul_comm _ _).trans hr)
  have hj : jump a z (V-U) x =
      ((a.S^3:ℝ):ℂ) * (⟪a.G z u,(V-U) (a.G z w)⟫_ℂ/L) := by
    rw [jump,Complex.ofReal_div,div_mul_eq_mul_div,←mul_div_assoc]
  rw [report_pulse,report_pulse,hh,carry_entry a b ha,slip_entry,hj]
  unfold u w T
  ring

end Critical.Tangent.Reading
