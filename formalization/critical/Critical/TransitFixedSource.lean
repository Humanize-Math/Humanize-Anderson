import Critical.TransitFrozenBase
import Critical.AnnulusFrozenOrder
import Critical.TransitEndProjection
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedSourceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

include hj ha in
theorem lower : Screen.Lower a (Screen.form (h.frozenLayer j z)) (t₀) (δ₀) :=
  ha.lower (s.grid.pos _) (h.frozen_gap hj z)

include hj ha in
theorem inverse_exists : ∃ T : UnitTorusOperator,
    IsDomainInverse (Local.op a (h.frozenLayer j z) (t₀)) T ∧ ‖T‖ ≤ t₀ / (δ₀) := by
  have ht := s.grid.pos (j+1)
  have hd : 0 < δ₀ := mul_pos (by norm_num) q.setup.pos
  apply (c₀).b.solve z (Screen.corr a (t₀)) (div_pos ht hd)
  intro u
  change _ ≤ _ * (⟪Local.op a (h.frozenLayer j z) (t₀) u,(u:UnitTorusL2)⟫_ℂ).re
  rw [Local.op_apply,inner_add_left,Complex.add_re,div_mul_eq_mul_div,le_div_iff₀ hd,mul_comm _ (δ₀)]
  have he := lower h hj z ha u
  rw [Screen.mass,Screen.level,Screen.form,div_mul_eq_mul_div,div_le_iff₀ ht] at he
  rw [mul_comm (t₀)]
  exact he

/-- At each face the physical Hamiltonian stays fixed. Only the bounded
screening correction changes. -/
def green := (inverse_exists h hj z ha).choose

theorem inverse : IsDomainInverse (Local.op a (h.frozenLayer j z) (t₀)) (green h hj z ha) :=
  (inverse_exists h hj z ha).choose_spec.1

theorem bound : ‖green h hj z ha‖ ≤ t₀ / (δ₀) :=
  (inverse_exists h hj z ha).choose_spec.2

theorem measurable : Measurable (fun z => green h hj z ha) :=
  (c₀).b.inverse_measurable (Screen.corr a (t₀)) (fun z => inverse h hj z ha)

def vector : UnitTorusDomain :=
  ⟨green h hj z ha f,(inverse h hj z ha).inDomain f⟩

theorem solved : Local.op a (h.frozenLayer j z) (t₀) (vector h hj z ha f) = f :=
  (inverse h hj z ha).apply_inverse f

def shift := Screen.corr a (t₀) - Screen.corr h.symbol (t₀)

def adjusted := f - shift (a:=a) h (j:=j) (green h hj z ha f)

theorem adjusted_lift :
    lift (c₀) z (adjusted h hj z ha f) = vector h hj z ha f := by
  have he : Screen.corr (c₀).a (t₀) = (c₀).a.L (c₀).s := by
    rw [← h.frozen_time hj,Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius (c₀).a
      (Real.exp_pos _),Real.log_exp,neg_neg]
  have hA : (c₀).T z = Local.op h.symbol (h.frozenLayer j z) (t₀) := by
    change (c₀).T z = Local.op (c₀).a ((c₀).b.A z) (t₀)
    rw [Local.op,he]
    rfl
  have ht : adjusted h hj z ha f = (c₀).T z (vector h hj z ha f) := by
    let u := vector h hj z ha f
    have hg := solved h hj z ha f
    rw [Local.op_apply] at hg
    rw [hA,adjusted,shift,ContinuousLinearMap.sub_apply,Local.op_apply]
    change f - (Screen.corr a (t₀) (u:UnitTorusL2) -
      Screen.corr h.symbol (t₀) (u:UnitTorusL2)) =
        h.frozenLayer j z u + Screen.corr h.symbol (t₀) (u:UnitTorusL2)
    calc
      _ = (h.frozenLayer j z u + Screen.corr a (t₀) (u:UnitTorusL2)) -
          (Screen.corr a (t₀) (u:UnitTorusL2) -
            Screen.corr h.symbol (t₀) (u:UnitTorusL2)) := congrArg (· - _) hg.symm
      _ = _ := by abel
  apply Subtype.ext
  rw [lift_eq,ht]
  exact ((c₀).inverse z).inverse_apply _

end Reference
end Critical.Shield.Frozen
