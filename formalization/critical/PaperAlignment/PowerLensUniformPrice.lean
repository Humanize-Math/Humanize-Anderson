import PaperAlignment.PowerLensIncomingSupport
import PaperAlignment.EarlierTrialResult
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensUniformPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot
open scoped ProbabilityTheory

theorem width_floor (hj : j ≤ endIndex) (X : TangentV) (hh : 0 ≤ H)
    (hN : 100 ≤ Real.log N) :
    Real.exp (-N)*H ≤ d.paperMajor X H j := by
  have ha := d.fit.pos hj
  have hb := d.fit.pos (Nat.zero_le (endIndex))
  have hr : rad j ≤ 1 := (Real.log_nonpos_iff ha.le).mp
    ((d.radius_upper hj).trans (by linarith only [s.pos]))
  have h₁ : H ≤ d.paperHeight X H :=
    (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _)
       (d.charge_nn hj X))).trans (d.paperHeight_le hj X H)
  refine mul_le_mul ?_ h₁ hh (by positivity)
  have he : Real.exp (-A) ≤ (r₀)/rad j :=
    (d.origin_radius_lower hN).trans (le_div_self hb.le ha hr)
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le he (by norm_num : (0:ℝ) ≤ 1/4))
  rw [←Real.exp_mul,Real.exp_le_exp]
  linarith only [s.pos,d.fit.high]

theorem width_raw_incoming {a : ℕ} (hj : j < endIndex) (X : TangentV)
    (hr : Regime C N θ) (hn : 2 ≤ N) (hN : 100 ≤ Real.log N) (hH : 0 ≤ H)
    (hp : let e := s.scheduled d.fit d.small hj.le
          d.JumpPaper e X j a (A^6*H) (2+6) c ∧ d.JumpRare e X j (a+1) (A^6*H)) :
    let Q := d.paperMajor X H j
    let D := 2*((a+6:ℕ):ℝ)+2
    Real.exp (-N)*(A^6*H) ≤ A^6*Q ∧
    d.RawIncoming hj X D c 2 (A^6*Q) (A^6*H) := by
  intro Q D
  let e := s.scheduled d.fit d.small hj.le
  obtain ⟨h₁,_⟩ := trial_reduce (d:=d) (e:=e) (K₀:=2) hj.le hH hp
  have h₂ := d.internal_price hj X hn hN le_rfl hH h₁
  have hQ : 0 ≤ Q := (d.charge_nn hj.le X).trans (d.charge_le_paperMajor hj.le X hH)
  have hD : 0 ≤ D := by unfold D; positivity
  have h₃ := d.transport_raw_data (by norm_num : (0:ℝ)<1/16) hj X hr hD hQ hH h₂
  refine ⟨transport_lower A (d.width_floor hj.le X hH hN),?_,?_⟩
  · intro u hu p hd
    rw [←d.internal_source hj X p]
    exact h₃.far u hu p hd
  intro u hu p hd
  rw [←d.internal_source hj X p]
  exact h₃.approx u hu p hd

end Board
end Gauge
end Critical.Shield.Method.Vary
end
