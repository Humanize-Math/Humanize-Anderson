import Critical.AnnulusBallShort

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "touching" => fun x => Room.touch (h₀) l x \ E

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem grow_plate (q : Plan β) (m : Method q.setup) (K : ℝ) :
    ∃ r : ℕ, ∀ {A B : ℝ} {s : Gauge W φ m B A} {j o : ℕ},
      j < s.grid.k → s.grid.t (j+1) ≤ A^o*s.grid.t 0 →
      (1+allGain m K)^j ≤ A^(o*r) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (1+allGain m K)
    (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  refine ⟨r,?_⟩
  intro A B s j o hj ht
  have he : (1+q.setup.g)^j*s.grid.t 0 = s.grid.t j := by
    clear ht
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,ih (Nat.lt_of_succ_lt hj),s.grid.full j hj]
  have hu : (1+q.setup.g)^j ≤ A^o := le_of_mul_le_mul_right
    (he.trans_le ((s.grid.step j hj).1.trans ht)) (s.grid.pos 0)
  rw [pow_mul]
  have hh := allGain_nn m K
  have hq := q.setup.ratio
  refine (pow_le_pow_left₀ (by positivity) hr.le j).trans ?_
  rw [←pow_mul,mul_comm r, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hu _

theorem short_sensor (hk : k ≤ endIndex) (hl : l < s.grid.k) (hp : RateProbes s K)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (z : ℕ → Ω) (x : UnitTorus) :
    d.sensor (X:=X) hk l z x ≤ sensorCost q K*t₀*
      ((1+allGain m K)^l*((σ₀)*shortSize s (v₀))*(h₀).width z + ‖d.U hk X l z‖) := by
  let v := (v₀)
  let c := (σ₀)
  let D := d.state hk X z l
  let U := (d.motion hk X).response l z
  let Y := (1+allGain m K)^l*(shortSize s v*(h₀).width z)
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hs := (h₀).initial_short hg v z
  have hm := allGain_nn m K
  have hw := (h₀).width_nn z
  have hv := shortSize_nn s v
  have hy : shortSize s v*(h₀).width z ≤ Y := le_mul_of_one_le_left
    (mul_nonneg hv hw) (one_le_pow₀ (le_add_of_nonneg_right hm))
  have h₁ : ‖Trajectory.Body.kinetic v.2.1‖ * s.reserve ≤ Y + ‖U‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hs.trans (hy.trans
      (le_add_of_nonneg_right (norm_nonneg _))))
  have h₂ : ‖D‖ ≤ Y + ‖U‖ := (norm_add_le _ _).trans (add_le_add
    (((h₀).kinetic_jet hl.le z v hp).trans (mul_le_mul_of_nonneg_left hs (by positivity))) le_rfl)
  refine (mul_le_mul_of_nonneg_left ((h₀).kinetic_sensor hl z hp h₁ h₂ x) hc.le).trans_eq ?_
  change c * (sensorCost q K*t₀*(Y+‖U‖)) =
    sensorCost q K*t₀*((1+allGain m K)^l*(c*shortSize s v)*(h₀).width z+‖c • U‖)
  rw [_root_.norm_smul c U,Real.norm_of_nonneg hc.le]
  unfold Y
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

