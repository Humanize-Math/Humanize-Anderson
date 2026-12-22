import PaperAlignment.EarlierLinearFull
import PaperAlignment.EarlierJointAll

/-! Physical observation times and a single sufficient cap for the motion and earlier terms. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot


variable {K₀ : ℝ}


include d e in
theorem earlier_shot_horizon (hβ : β ≤ 1/100000000) (hk : k < endIndex)
    (hl : rad k ≤ obsR) (hu : obsR ≤ rad (k+1)) :
    y ≤ -β*A ∧ (obs) ≤ (last) ∧ (obs) < s.grid.k := by
  have ha := s.pos
  have ht := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans (d.radius_upper hk)
  have he : y ≤ -Critical.Budget.a*A := by unfold Critical.Budget.a; linarith only [ht]
  have hb : -Critical.Budget.a*A ≤ -β*A := by
    unfold Critical.Budget.a
    linarith only [mul_le_mul_of_nonneg_right hβ ha.le,ha]
  have hf : -β*A = s.grid.logPoint s.grid.k := (final_radius (s.sample 0)).symm
  have hv := (s.grid.first_spec (((s.grid.logPoint_mono (Nat.zero_le _)).trans e.arc.1).trans he)
    (hb.trans_eq hf)).2
  exact ⟨he.trans hb,s.grid.first_le (he.trans hv.2),
    (d.shot_between hk hl hu).2.2.trans_lt (d.restart_level_open hk)⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem earlier_board_strength {x : State}
    (hx : Trajectory.Body.Safe β (2*J) A x) :
    (-A,x,(0:State)) ∈ Plate β J A ∧ 0 < x.2.1 ∧ x.2.1^2 * N ≤ 64 := by
  have ha := s.pos
  have hg := Real.pi_pos.trans_le hx.strength.1
  have hc : x.2.1 * Real.sqrt A ≤ 8 :=
    hx.strength.2.trans (by linarith only [Real.pi_le_four])
  refine ⟨?_,pos_of_mul_pos_left hg (Real.sqrt_nonneg _),?_⟩
  · change A ≤ - -A ∧ - -A ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*J) (- -A) x
    rw [neg_neg]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have hq := pow_le_pow_left₀ hg.le hc 2
  rw [mul_pow,Real.sq_sqrt ha.le] at hq
  exact (mul_le_mul_of_nonneg_left d.fit.low (sq_nonneg _)).trans (by linarith only [hq])

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem earlier_board_cap {x : State} (hR : 0 < R)
    (hrun : Through (s.sample x) P (-β*A) (2*R)) :
    withinCap (s.sample x) P (11*R*(s.sample x).i.variance) (s.sample x).r.k := by
  intro i hi t ht
  have he := ht.2.trans ((s.sample x).r.logPoint_mono hi)
  have hs := hrun i hi.le t ht (he.trans_eq (final_radius (s.sample x)))
  exact hs.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hR]) (s.sample x).i.variance_pos)

end Board
end Gauge
end Critical.Shield.Method.Vary