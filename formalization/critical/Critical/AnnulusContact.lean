import Critical.AnnulusEntry
import Critical.MeterSandwich
import Critical.ClockThermalMotion

noncomputable section
namespace Critical.Shield.Method.Vary.Lens.Annular
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularContactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
variable {Ω : Type} [MeasurableSpace Ω] {v R : Ω → Operator} {K : ℝ} {a L : Operator}

variable {β : ℝ} (y : Contact Ω β) (z : Ω)

theorem resolved (a : RealAxis.HeatSymbol) (h : IsDomainInverse (a.screened y.s (y.b.A z)) (R z)) :
    IsUnit (denominator (principal y.b.ref) (a.L y.s) (y.b.V z)) ∧
    green (principal y.b.ref) (a.L y.s) (y.b.V z) = R z := by
  have he : ∀ f, denominator (principal y.b.ref) (a.L y.s) (y.b.V z) f =
      a.screened y.s (y.b.A z) (lift f) := by
    intro f
    rw [denominator,ContinuousLinearMap.add_apply,principal_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,RealAxis.HeatSymbol.screened_apply]
    change _ = (y.b.ref.D (lift f) + y.b.V z (free.G f)) + _
    rw [add_assoc]
    rfl
  obtain ⟨hu,hh⟩ := normalized h he
  exact ⟨hu,hh.symm⟩

theorem symmetry (a : RealAxis.HeatSymbol) (h : IsDomainInverse (a.screened y.s (y.b.A z)) (R z))
    (f g : UnitTorusL2) : ⟪R z f,g⟫_ℂ = ⟪f,R z g⟫_ℂ := by
  let x (u) : UnitTorusDomain := ⟨R z u,h.inDomain _⟩
  have he : ⟪(x f:UnitTorusL2),a.screened y.s (y.b.A z) (x g)⟫_ℂ =
      ⟪a.screened y.s (y.b.A z) (x f),(x g:UnitTorusL2)⟫_ℂ := by
    rw [RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply,
      inner_add_left,inner_add_right,y.b.symmetric,a.sym_L]
  rw [show a.screened y.s (y.b.A z) (x g) = g from h.apply_inverse g,
    show a.screened y.s (y.b.A z) (x f) = f from h.apply_inverse f] at he
  exact he

def model : Elliptic y.b.V y.G (y.S/β) where
  a := principal y.b.ref
  L := y.a.L y.s
  unit z := (resolved (R:=y.G) y z y.a (y.inverse z)).1
  val z := (resolved (R:=y.G) y z y.a (y.inverse z)).2
  symm z := symmetry (R:=y.G) y z y.a (y.inverse z)
  upper z := (y.solve z).choose_spec.2

def reference (ha : Screen.Near y.a β) (hb : β ≤ 1) :
    Elliptic y.b.V y.fixedG (y.S/(β/2)) where
  a := principal y.b.ref
  L := Screen.iso.L y.s
  unit z := (resolved (R:=y.fixedG) y z Screen.iso (y.fixed_spec ha hb z).1).1
  val z := (resolved (R:=y.fixedG) y z Screen.iso (y.fixed_spec ha hb z).1).2
  symm z := symmetry (R:=y.fixedG) y z Screen.iso (y.fixed_spec ha hb z).1
  upper z := (y.fixed_spec ha hb z).2

end Critical.Shield.Method.Vary.Lens.Annular
