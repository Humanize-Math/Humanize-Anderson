import Critical.MeterAffine
import Critical.MeterScalar

/-! Exact variation of the actual fixed-reference meter, without
a sign restriction on the displacement or a differentiability hypothesis. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open Classical in
def potentialAt (s : Gauge W φ m B A) (j : ℕ) (w : Input) (z : ℕ → Ω) :=
  if h : s.Room w then (h.stage j).V (restore W z) else 0

theorem Room.potential (h : s.Room w) (j : ℕ) (z : ℕ → Ω) :
    s.potentialAt j w z = (h.stage j).V (restore W z) := by
  rw [potentialAt,dif_pos h]

namespace Shot
variable (p : s.Shot y)

def solution (h : s.Room w) (z : ℕ → Ω) : UnitTorusDomain :=
  ⟨(h.contact p.bound p.arc).fixedG z e₀,
    ((h.contact p.bound p.arc).fixed_spec h.near q.short z).1.inDomain _⟩

open Classical in
def state (w : Input) (z : ℕ → Ω) :=
  if h : s.Room w then p.solution h z else 0

theorem state_eq (h : s.Room w) (z : ℕ → Ω) :
    p.state w z = p.solution h z := by rw [state,dif_pos h]

theorem state_value (h : s.Room w) (z : ℕ → Ω) :
    p.sample w z =
      ((⟪e₀,(p.state w z : UnitTorusL2)⟫_ℂ).re - refValue y)/refValue y^2 := by
  rw [p.value h,p.state_eq h]
  rfl

theorem solves (h : s.Room w) (z : ℕ → Ω) :
    (h.contact p.bound p.arc).fixedOp z (p.state w z) = e₀ := by
  rw [p.state_eq h]
  exact ((h.contact p.bound p.arc).fixed_spec h.near q.short z).1.apply_inverse _

theorem expand (h : s.Room w) (z : ℕ → Ω) (f : UnitTorusDomain) :
    (h.contact p.bound p.arc).fixedOp z f =
      (h.stage (s.grid.firstFace y)).ref.D f +
        s.potentialAt (s.grid.firstFace y) w z (f:UnitTorusL2) +
        Screen.iso.L (-y) (f:UnitTorusL2) := by
  rw [h.potential,Contact.fixedOp,RealAxis.HeatSymbol.screened_apply,Sample.apply]
  rfl

theorem symm (h : s.Room w) (z : ℕ → Ω) (f : UnitTorusDomain) :
    ⟪(h.contact p.bound p.arc).fixedOp z f,(p.state w z:UnitTorusL2)⟫_ℂ =
      ⟪(f:UnitTorusL2),e₀⟫_ℂ := by
  conv_rhs => rw [← p.solves h z]
  rw [Contact.fixedOp,RealAxis.HeatSymbol.screened_apply,RealAxis.HeatSymbol.screened_apply,
    inner_add_left,inner_add_right,Screen.iso.sym_L,Sample.symmetric]

theorem variation {v : Input} {θ : ℝ} (h : s.Room w) (g : s.Room (w+θ • v))
    (ht : θ ≠ 0) (z : ℕ → Ω) :
    Tangent.change p.sample v (w,θ) z =
      -(⟪kineticJet v.2.1 (p.state w z) +
          (θ⁻¹ • (s.potentialAt (s.grid.firstFace y) (w+θ • v) z -
            s.potentialAt (s.grid.firstFace y) w z))
            (p.state w z:UnitTorusL2),
        (p.state (w+θ • v) z:UnitTorusL2)⟫_ℂ).re / refValue y^2 := by
  let f := p.state w z
  let k := p.state (w+θ • v) z
  let j := s.grid.firstFace y
  let D := θ⁻¹ • (s.potentialAt j (w+θ • v) z - s.potentialAt j w z)
  have he : (g.contact p.bound p.arc).fixedOp z f - (h.contact p.bound p.arc).fixedOp z f =
      (θ:ℂ) • (kineticJet v.2.1 f + D (f:UnitTorusL2)) := by
    rw [p.expand g,p.expand h,add_sub_add_right_eq_sub,add_sub_add_comm,
      kineticJet_eq h g,smul_add]
    congr 1
    change _ = (θ:ℂ) • (θ⁻¹ •
      ((s.potentialAt j (w+θ • v) z - s.potentialAt j w z) (f:UnitTorusL2)))
    rw [Complex.coe_smul,smul_inv_smul₀ ht,ContinuousLinearMap.sub_apply]
  have hr := congrArg (fun u => (⟪u,(k:UnitTorusL2)⟫_ℂ).re) he
  have hc : (⟪(f:UnitTorusL2),e₀⟫_ℂ).re = (⟪e₀,(f:UnitTorusL2)⟫_ℂ).re := by
    rw [← inner_conj_symm,Complex.conj_re]
  change (⟪_ - _,(p.state (w+θ • v) z:UnitTorusL2)⟫_ℂ).re =
    (⟪(θ:ℂ) • _,(k:UnitTorusL2)⟫_ℂ).re at hr
  rw [inner_sub_left,p.symm g,show (h.contact p.bound p.arc).fixedOp z f = e₀
      from p.solves h z,Complex.sub_re,hc,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul] at hr
  change (p.sample (w+θ • v) z - p.sample w z)/θ =
    -(⟪kineticJet v.2.1 f + D (f:UnitTorusL2),(k:UnitTorusL2)⟫_ℂ).re / refValue y^2
  rw [p.state_value g,p.state_value h,← sub_div,sub_sub_sub_cancel_right,
    div_right_comm,← neg_sub,neg_div,show _ = θ*_ from hr,mul_div_cancel_left₀ _ ht]

end Shot
end Gauge
end Critical.Shield.Method.Vary
