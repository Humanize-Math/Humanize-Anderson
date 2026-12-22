import PaperAlignment.PowerCrudeFreeMoment
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCovVelocityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

open Shot FreeSum LinearFlow TwoLoop.Physical

private theorem mode_arithmetic {D V Z E C A : ℝ} (he : 0 ≤ E) (ha : 3 ≤ A)
    (hz : Real.exp (-6*A) ≤ Z) (hl : V*D ≤ Real.exp A) :
    V*(D/Z*(3*(Real.exp ((C+52)*A)*E))) ≤ Real.exp ((C+60)*A)*E := by
  have hz' := (Real.exp_pos _).trans_le hz
  have hi : 1/Z ≤ Real.exp (6*A) :=
    (one_div_le_one_div_of_le (Real.exp_pos _) hz).trans_eq (by
      rw [one_div,←Real.exp_neg];ring_nf)
  have hc : 3 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  calc
    _ = 3*(V*D)*(1/Z)*Real.exp ((C+52)*A)*E := by ring
    _ ≤ Real.exp A * Real.exp A * Real.exp (6*A)*Real.exp ((C+52)*A)*E := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul ((mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3)).trans
          (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)) hi (by positivity)
          (by positivity)) (by positivity)) he
    _ = _ := by rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]; ring_nf

theorem rowVelocity_high (hj : j ≤ endIndex) (X : TangentV)
    (hm : d.Retention) (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 3 ≤ A) (hB : 8*((2+1)+B+1)+2 ≤ A)
    (hcost : ‖obs 0‖ * (4/β^2) ≤ Real.exp A) :
    Capped ν₀ 256 (d.rowVelocity hj X) (Real.exp ((historyExponent m+60)*A)*H) := by
  have hA := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) hy
  let b := d.site hj
  let p := s.scheduled d.fit d.small hj
  have hs : Real.exp (-6*A) ≤ s.startTime :=
    micro_bottom (by norm_num) (s.start 0).hb hB (by rw [record_length];linarith only [s.pos])
  have ht : Real.exp (-6*A) ≤ b.S :=
    hs.trans ((s.grid.first _ p.bound).trans (s.grid.onArc p.bound p.arc).before)
  let Y := Real.exp ((historyExponent m+52)*A)*H
  let D := 4/β^2/b.S
  have ht' := b.positive
  have hd : 0 ≤ D := by unfold D; positivity
  have hZ : Capped ν₀ 256 (fun z => p.forwardMap (h₀) (r₀) z X) (D*(3*Y)) := by
    refine (d.forward_256 hj X (hh.2.1 _ p.bound)).mono (mul_le_mul_of_nonneg_left ?_ hd)
    change _ + Y ≤ _
    have hy' : 0 ≤ Y := by unfold Y; positivity
    unfold Y at hy' ⊢
    linarith only [hy',hz]
  exact (hZ.weighted (norm_nonneg (obs 0))
    (.of_forall fun z => (obs 0).le_opNorm (p.forwardMap (h₀) (r₀) z X))).mono
    (mode_arithmetic hy hn ht hcost)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
