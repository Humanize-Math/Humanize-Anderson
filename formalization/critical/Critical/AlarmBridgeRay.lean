import Critical.AlarmBridgeInverse
import Critical.AlarmBridgeSurface
import Critical.JointCascade

/-! A true mass line with a fixed cutoff, kinetic matrix, tape and
mesh. Clamping is used only to define an inverse on the whole line,
and does not change it on the physical mass interval. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath

def MassRay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) :=
  Σ p : Record.Point N 2, Mesh q.setup N (micro (2+1) B p.i) ×
    PLift (Start φ (Seed.copy W 0) q.setup (2+1) B N p.i ∧
      Fits q.setup N ⌊p.i.length⌋₊ m.width.B ∧ Principal p.kinetic ∧ β ≤ 10*q.δ)

namespace MassRay
variable (b : MassRay W φ m B N)

def p : Record.Point N 2 := b.1
def r : Mesh q.setup N (micro (2+1) B b.p.i) := b.2.1
theorem start : Start φ (Seed.copy W 0) q.setup (2+1) B N b.p.i := b.2.2.down.1
theorem fit : Fits q.setup N ⌊b.p.i.length⌋₊ m.width.B := b.2.2.down.2.1
theorem principal : Principal b.p.kinetic := b.2.2.down.2.2.1
theorem step (d : MassRay W φ m B N) : β ≤ 10*q.δ := d.2.2.down.2.2.2

def compress (N c : ℝ) := Secant.Mass.clamp (-(2*Real.exp (2*N))) (2*Real.exp (2*N)) c

theorem limit (N c : ℝ) : |compress N c| ≤ 2*Real.exp (2*N) :=
  abs_le.mpr (Secant.Mass.clamp_mem (neg_le_self (by positivity)) c)

theorem variation (N c v : ℝ) : |compress N c-compress N v| ≤ |c-v| := by
  have hh : LipschitzWith 1 (compress N) :=
    (LipschitzWith.id.max_const _).min_const _
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hh.dist_le_mul c v

def next (c : ℝ) := atMass b.p (compress N c) (limit N c)

def endFace : SectionAt b.r := b.r.onArc le_rfl (b.r.arc_left b.r.k)

def reached (c : ℝ) : Contact (ℕ → Ω) β :=
  m.physicalContact W φ q (b.next c) b.r b.start b.endFace b.fit b.principal b.step

def staged (c : ℝ) :=
  m.startAt b.p.i b.r B (compress N c) b.p.kinetic (Readout.reference b.p)
    b.start.good.2.1.1 b.r.k b.r.k

theorem equality (c : ℝ) (z : ℕ → Ω) :
    (b.staged c).A (m.data W φ b.p.i b.r b.r.k (restore W z)) = (b.reached c).b.A z :=
  m.same_start W φ b.p.i b.r B (compress N c) b.p.kinetic (Readout.reference b.p)
    b.start.good.2.1.1 b.r.k b.r.k le_rfl (restore W z)

theorem difference (c v : ℝ) (z : ℕ → Ω) (u : UnitTorusDomain) :
    let x := m.data W φ b.p.i b.r b.r.k (restore W z)
    (b.reached v).T z u - (b.reached c).T z u =
      ((b.staged v).V x - (b.staged c).V x) (u:UnitTorusL2) := by
  intro x
  have href (t : ℝ) : (b.staged t).ref = b.p.kinetic :=
    m.base_ref b.p.i b.r B (compress N t) b.p.kinetic (Readout.reference b.p)
      b.start.good.2.1.1 b.r.k b.r.k
  have he (t : ℝ) : (b.reached t).T z u = (b.staged t).A x u +
      (Readout.reference b.p).L b.endFace.s (u:UnitTorusL2) := by
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,← b.equality]
    rfl
  rw [he,he,add_sub_add_right_eq_sub,Modes.Sample.apply,Modes.Sample.apply,href,href,
    add_sub_add_left_eq_sub,ContinuousLinearMap.sub_apply]

theorem paid (norms : Collar.normalized m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c v z (u : UnitTorusDomain),
      ‖(b.reached v).T z u-(b.reached c).T z u‖ ≤ C*|v-c| * ‖(u:UnitTorusL2)‖ := by
  obtain ⟨C,hC,h⟩ := m.start_variation b.p.i b.p.kinetic b.start.good.2.1.1 b.r.k b.r
    (matrixCube_of_upper b.p.symm b.p.cube) b.start.hl b.start.hb b.fit rfl b.principal
    b.start.good norms b.r.k le_rfl
  refine ⟨C,hC,fun c v z u => ?_⟩
  rw [b.difference]
  have hw := h (compress N v) (compress N c)
    (point_mass b.p.size.length (limit N v)) (point_mass b.p.size.length (limit N c))
    (m.data W φ b.p.i b.r b.r.k (restore W z))
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hw.trans (mul_le_mul_of_nonneg_left (variation N v c) hC)) (norm_nonneg _)

theorem time (c : ℝ) : (b.reached c).S = RealAxis.HeatSymbol.time (β*N) := by
  change RealAxis.HeatSymbol.time (-b.r.logPoint b.r.k) = _
  rw [b.r.logPoint_time,min_self,b.r.stop,RealAxis.HeatSymbol.time,sq,← Real.exp_add]
  congr 1
  ring

def slice (norms : Collar.normalized m) : Trajectory.FirstContact.Slice (ℕ → Ω) β
    (RealAxis.HeatSymbol.time (β*N)) where
  y := b.reached
  time := b.time
  constant := by
    intro c
    change matrixSymbol b.p.G 0 = 1
    simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]
  K := (b.paid norms).choose
  pos := (b.paid norms).choose_spec.1
  change := (b.paid norms).choose_spec.2

end MassRay
end Critical.Shield.Method.Vary

