import Critical.TangentFlowSpacePairJoin
import Critical.AnnulusPointMeas
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpacePairBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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


def MarkedJump {i : ℕ} (hi : i ≤ endIndex) (X : TangentV) {l : ℕ} (hj : l < s.grid.k)
    (H : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  (∀ k, (h₀).pulseCharge (r.response l) (r.response (l+1)) a hj v k (impulsePrice A H)) ∧
  (h₀).pulseSpeed (r.response l) a l v ((h₀).safe (l+1)) (impulsePrice A H)

def PulseRoom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B N : ℝ) : Prop :=
  ∀ {A θ : ℝ} {w : Input} {s : Gauge W φ m B A} (_ : Fit N A θ) (_ : s.Room w),
    (∀ l < s.grid.k, 2*Real.pi*Real.sqrt (s.grid.t (l+1)) ≤ 1) ∧
    8/β^2 ≤ Real.exp A ∧
    ∀ {H : ℝ}, 0 ≤ H →
      q.setup.M * quarterPrice A *
        (6*impulsePrice A H*pulseCost W φ m B + impulsePrice A H*(pulseCost W φ m B)^2) +
          Real.exp (-(A/400))*H ≤ grading N * (Cubic.allowanceScale N*w.2.1.2.1*H)/8000514

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulseRoom (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, PulseRoom W φ m B N := by
  filter_upwards [jumpRoom W φ m B,pulse_activation_small q W φ m B,
    eventually_ge_atTop (8/β^2)] with N hu hb hβ A θ w s f h
  exact ⟨(hu f h).1,(hβ.trans f.low).trans
    (by linarith only [Real.add_one_le_exp A]),fun hh => hb f h hh⟩

theorem pulse_columns (hw : PulseRoom W φ m B N) (hs : d.SafeCost) (h : Regime C N θ)
    (hj : j < endIndex) (ha : (h₀).Activation (indices (j+1)) (Real.exp (-(1/50)*A)))
    {l : ℕ} {hl : l < s.grid.k} (hk : l ∈ Set.Ico (indices j) (indices (j+1)))
    (hh : 0 ≤ H) (hv : d.VelocityCost X H) (hm : d.MarkedJump hj.le X hl H) :
    d.TiltedPrice hj.le X hl (grading N*(Cubic.allowanceScale N*w.2.1.2.1*H)/8000514) := by
  obtain ⟨hπ,hβ,hd⟩ := hw d.fit (h₀)
  let r := d.motion hj.le X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  have hoff : r.off (l+1) := by
    refine (d.motion_off hj.le X _).mpr ?_
    intro i hi
    exact Nat.lt_succ_of_le ((d.level_le hj.le hi.le h).trans hk.1)
  have he := r.aligned a d.room hl (by linarith only [s.large]) hoff
    (forward (r₀) w.2.1.2.1 X)
  have hf := pulse_missed d hs hj hk.2 hβ hh
  have hp : (h₀).Activation (l+1) (Real.exp (-(1/50)*A)) :=
    fun i hi => ha i (hi.trans_le hk.2)
  intro k
  exact (h₀).pulse_join (r.response l) (r.response (l+1)) a hl (r₀) X k
    (mul_nonneg (Real.exp_pos _).le hh)
    ((h₀).pulse_price _ _ _ hl (hπ _ hl) hp (Real.exp_pos _).le (quarter_nonneg _)
      (quarter_large _) _ _ he (hm.1 k) hm.2)
    ((h₀).missed_price _ _ _ hl _ _ _ (hv hj.le _ hl.le) (hv hj.le _ hl) hf)
    (hd hh)

end Board
end Gauge
end Critical.Shield.Method.Vary
