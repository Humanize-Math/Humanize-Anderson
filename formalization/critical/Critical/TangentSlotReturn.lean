import Critical.TangentSlotEarlier
import Critical.TangentSlotReport
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000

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

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotReturnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotReturnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem face_eq {a b : Contact (ℕ → Ω) β}
    (hs : a.s = b.s) (hb : a.b = b.b) (ha : a.a = b.a) : a = b := by
  cases a
  cases b
  simp only at hs hb ha
  subst_vars
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozen_to_face (hd : DecisionJets W φ m B) (hi : i < s.grid.k) :
    (h₀).frozenFace hi = (h₀).contact hi.le (s.grid.arc_right i) :=
  face_eq rfl (congrArg (restrictSample (restore_measurable W))
    ((hd (h₀) hi).1 i (Nat.lt_succ_self i)).symm) rfl

def pulseRead (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k) (x : PT) (z : ℕ → Ω) :=
  let a := (h₀).contact hi.le (s.grid.arc_right i)
  Reading.report a.positive (Shot.sandwich a z (forward (r₀) w.2.1.2.1 X).2.1
    (d.supplied X hk i z)) x

theorem pulse_price (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (hi : i < s.grid.k) (x : PT) :
    ∀ᵐ z ∂(ν₀).restrict ((h₀).safe i),
      (σ₀)*frozenEntry s i 1 (d.frozenOld hk X hi) x z =
      ‖d.pulseRead ((pause_le s N θ k i).trans hk) X hi x z‖ := by
  have hc : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hv : (-(σ₀)) • (v₀) = forward (r₀) w.2.1.2.1 X := by
    unfold passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  let a := (h₀).frozenFace hi
  have he (z : ℕ → Ω) (T : Op) :
      ‖Reading.report a.positive (Shot.sandwich a z (v₀).2.1 T) x‖ =
      slotKernel a z (v₀).2.1 T x.1 x.2 := by
    rw [Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (pow_nonneg a.positive.le 3)]
    rfl
  have hp := (pause_le s N θ k i).trans hk
  filter_upwards [d.supplied_scale hp X hi.le] with z hz
  rw [d.frozen_evaluation,hs.state hi.le hp X z]
  simp only [pulseRead,←d.frozen_to_face hd hi,hz,←hv]
  change _ = ‖Reading.report a.positive (Shot.sandwich a z (-(σ₀) • (v₀).2.1)
    (-(σ₀) • d.state hp X z i)) (x.1,x.2)‖
  rw [report_scale a z (-(σ₀)) (v₀).2.1 (d.state hp X z i) x.1 x.2,
    norm_mul,Complex.norm_real,norm_neg,Real.norm_of_nonneg hc.le,he]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem report_normal (a : Contact (ℕ → Ω) β) (T : Op) (x : PT) :
    Reading.report a.positive T x =
      ((a.S^3:ℝ):ℂ)*(((a.base^2:ℝ):ℂ)*
        ⟪normalPulse a x.1,T (normalPulse a x.2)⟫_ℂ) := by
  have hp : (a.base:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a.base_pos.ne'
  rw [Reading.report_pulse,normalPulse,normalPulse,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_inv,Complex.ofReal_pow]
  unfold Reading.pulse
  field_simp
  ring

def pulseChange (a : Contact (ℕ → Ω) β) (U V : (ℕ → Ω) → Op) (p : PT) (z : ℕ → Ω) :=
  ⟪a.G z (normalPulse a p.1),(V z - U z) (a.G z (normalPulse a p.2))⟫_ℂ

theorem pulse_restart (hk : k ≤ endIndex) (X : TangentV) (hi : i < s.grid.k)
    (hj : j ≤ endIndex) (p : PT) (z : ℕ → Ω) :
    let a := (h₀).contact hi.le (s.grid.arc_right i)
    d.pulseRead hk X hi p z =
      ((a.S^3:ℝ):ℂ)*(d.pulseMark hj X a p z -
        pulseChange a (d.force hj hj X) (d.supplied X hk i) p z) := by
  intro a
  let b := d.site hj
  let v := forward (r₀) w.2.1.2.1 X
  let D := d.force hj hj X
  let E := d.supplied X hk i
  simp only [pulseRead,report_normal]
  rw [Shot.restart a b z (a.principal.trans b.principal.symm) v.2.1 _ (D z)]
  unfold pulseMark cross pulseChange
  rw [d.current_eq]

end Board
end Gauge
end Critical.Shield.Method.Vary
