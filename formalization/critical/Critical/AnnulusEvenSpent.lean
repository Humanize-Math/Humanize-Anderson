import Critical.AnnulusEvenEdge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenSpentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 185000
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


open Shot.Backheat


include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem level_open (hj : j ≤ endIndex) :
    level s N θ j < s.grid.k := by
  let t := Real.log (rad j)
  have ht := s.scheduled d.fit d.small hj
  have he : t < s.grid.logPoint s.grid.k := by
    have hh : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
    rw [hh]
    have hu := d.small
    exact (d.radius_upper hj).trans_lt
      (by linarith only [s.pos,mul_le_mul_of_nonneg_right hu s.pos.le])
  exact lt_of_le_of_ne ht.bound fun hh => by
    have hm : s.grid.logPoint (s.grid.firstFace t) ≤ t := ht.arc.1
    change s.grid.firstFace t = s.grid.k at hh
    rw [hh] at hm
    exact not_le.mpr he hm

private theorem lost_tail {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ A in atTop, ∀ {Z : ℝ}, 0 ≤ Z →
      Real.exp (-(ε*A^2))*(Real.exp (ε/2*A^2)*Z+Real.exp (ε/2*A^2)*Z) ≤
        Real.exp (-K*A)*Z := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((K+1)/(ε/2))] with A ha hu Z hz
  have h₂ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  rw [←add_mul,←two_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hz
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).mp hu)
    (zero_le_one.trans ha)]

theorem spent_128 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B θ M K : ℝ) (hp : m.Profiles)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {A} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ (X : TangentV) {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Even.Capped ν₀ 128 (fun z => d.spent hj z X * Real.exp (-(ε*A^2)))
          (Real.exp (-K*A)*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (lost_tail hε K)
  filter_upwards [tiny_128 W φ m B θ M hp (half_pos hε),eventually_ge_atTop L] with N hf hn
  intro A s w d hl hg X j hj
  have he := hf d hl hg X (k:=j+1) hj
  have hu := he _ (d.level_open (show j+1 ≤ Tangent.Radii.count N A θ from hj)).le
  have hv := he _ (d.level_open hj.le).le
  refine ((hu.sub hv (by decide)).weighted (Real.exp_pos (-(ε*A^2))).le ?_).mono
    (hL A (hn.trans d.fit.low) (norm_nonneg _))
  refine .of_forall fun z => ?_
  unfold spent
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),mul_comm]
  exact le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
