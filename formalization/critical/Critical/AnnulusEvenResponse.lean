import Critical.AnnulusPointFlow
import Critical.AnnulusEvenAverage
import Critical.AnnulusEvenCap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

theorem response_128 (hk : k ≤ endIndex) (X : TangentV) {D : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hg : ∀ l ≤ s.grid.k, (Room.motionBudget s:ℝ)*
      ‖(h₀).combined (coord (endLevel+1)) l‖ ≤ C)
    (hb : ∀ i < k, ∀ t, Even.Bound ν₀ 128 ((d.walk X k i).read t)
      (D / scaling w A (r₀) X))
    (l : ℕ) (hl : l ≤ s.grid.k) :
    Even.Capped ν₀ 128 (d.U hk X l) (C * annularGain A 64 * D) := by
  let c := scaling w A (r₀) X
  have hv : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let u := d.motion hk X
  let b := scan (d.walk X k) N θ k
  have he : Even.Bound ν₀ 128 (u.perturb.average (u.offset : Measure UnitTorus))
      (annularGain A 64*(D/c)) :=
    b.average_even W ((h₀).channels (endLevel)) (ρ:=(u.offset:Measure UnitTorus))
      (u.pairs.stencil (endLevel)) (by decide:(64:ℕ)≠0) (div_nonneg hd hv.le)
      (fun i t => hb i.1.1 i.1.1.isLt (place i t))
  have hr : ∀ᵐ z ∂ν₀, ‖d.U hk X l z‖ ≤
      c*C*‖u.perturb.average (u.offset : Measure UnitTorus) z‖ := by
    refine .of_forall fun z => ?_
    change ‖c • u.response l z‖ ≤ _
    rw [_root_.norm_smul c (u.response l z),Real.norm_of_nonneg hv.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((((h₀).jointRate (coord (endLevel+1)) l z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (((h₀).jointRate_bound (coord (endLevel+1)) hl z).trans (hg l hl))
        (norm_nonneg _))) hv.le
  refine (he.capped.weighted (mul_nonneg hv.le hc) hr).mono ?_
  exact le_of_eq (by field_simp; ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
