import Critical.AnnulusDriftFilter


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularDriftReleaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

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

variable {τ : ℝ} (hτ : 0 < τ)
local notation "heat₀" => torusFourierHeat (L := 1) τ hτ.le
local notation "Vec" => UnitTorusL2
local notation "K₁" => a.a.shortGreen a.s
local notation "K₀" => b.a.shortGreen b.s
local notation "F₀" => b.field z

/-- The mask contribution on the incoming later Green column. -/
def inserted (x : UnitTorus) := (a.b.V z - b.b.V z) (a.G z (pulse a x))

def earlierColumn (x : UnitTorus) := returned a b z (pulse a x) + inserted a b z x

theorem earlierColumn_eq (x : UnitTorus) :
    earlierColumn a b z x = pulse a x - exchange a b (a.G z (pulse a x)) := by
  rw [earlierColumn,returned,inserted,Shield.Method.Vary.Gauge.Shot.increment,exchange,
    ContinuousLinearMap.add_apply]
  abel

theorem unfiltered_identity (he : a.b.ref.D = b.b.ref.D) (h : a.a = b.a) (x : UnitTorus) :
    earlierColumn a b z x - bridge a b (pulse a x) =
    exchange a b (K₁ (inserted a b z x - F₀ (K₀ (returned a b z (pulse a x))))) := by
  have hh := slip_split a b z he h x
  let f := pulse a x
  let T := F₀ (K₀ (returned a b z f))
  let E := inserted a b z x
  change returned a b z f - bridge a b f = (bridge a b - 1 : Op) T - bridge a b E at hh
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at hh
  change returned a b z f + E - bridge a b f = exchange a b (K₁ (E - T))
  rw [add_sub_right_comm,hh]
  change ((1-exchange a b*K₁: Op) T - T - (1-exchange a b*K₁: Op) E + E) = _
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    map_sub,map_sub]
  abel

def warmed (T : Op) : Op := heat₀ * T * heat₀

theorem filtered_identity (he : a.b.ref.D = b.b.ref.D) (h : a.a = b.a)
    (ha : 2*τ ≤ a.S/8) (hb : 2*τ ≤ b.S/8) (x : UnitTorus)
    {u v : Vec} (hu : heat₀ u = earlierColumn a b z x)
    (hv : heat₀ v = bridge a b (pulse a x)) :
    u - v = stripDiff a b ha hb (K₁ (
      heat₀ (inserted a b z x + F₀ (K₀ (inserted a b z x))) -
      warmed hτ F₀ (K₀ u))) := by
  have heq : returned a b z (pulse a x) = heat₀ u - inserted a b z x := by
    rw [hu,earlierColumn,add_sub_cancel_right]
  apply heat_inj hτ
  rw [map_sub,hu,hv,unfiltered_identity a b z he h,heq,
    ← stripDiff_heat a b hτ (ha := ha) (hb := hb),heat_green a hτ]
  congr 3
  rw [warmed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    heat_green b hτ,←map_sub,map_sub (K₀),map_sub (F₀)]
  congr 1
  abel

end Critical.Tangent.Reading

