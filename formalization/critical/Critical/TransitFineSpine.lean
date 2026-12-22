import Critical.TransitFineSensors
import Critical.TransitFineTest

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineSpineFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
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

variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

open Shot.Sparse


theorem follow_silent (hr : Regime C N θ) {v : Input} {y : ℝ} (p : t.Shot y)
    (h : t.Room w) (hw : ∀ᶠ u in 𝓝 w, t.Room u) (he : Prefix s t)
    (hk : k ≤ endIndex) (X : TangentV) (hlo : Real.exp (-A/88) ≤ rad k)
    (hhi : rad k ≤ Real.exp (-A/90)) :
    ∀ᵐ z ∂((ν₀).restrict (h.safe (t.grid.firstFace y))),
      h.Follows z v (fun j => Shot.Sparse.velocity h v (d.follow h hk X) j z)
        (t.grid.firstFace (Real.log (rad k))) (t.grid.firstFace y) := by
  have hx₀ : Real.log (rad k) ≤ -A/90 := (Real.log_le_iff_le_exp
    ((Real.exp_pos _).trans_le hlo)).mpr hhi
  have hx₁ : Real.log (rad k) < -β*A := by
    linarith only [hx₀,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  obtain ⟨_,hg⟩ := he.shot (s.scheduled d.fit d.small hk) hx₁
  refine Shot.Propagates.along h (U:=d.follow h hk X) ?_
  refine h.propagates (coord ((last)+1)) (d.motion hk X).perturb
    ((d.motion hk X).offset : Measure UnitTorus) v hw p.bound ?_
  intro l hl
  refine (d.motion hk X).silent (by linarith only [s.large]) ((d.motion_off hk X _).mpr ?_)
  rw [← hg] at hl
  intro i hi
  exact Nat.lt_succ_of_le ((d.level_le hk hi.le hr).trans (Finset.mem_Ico.mp hl).1)

def SlabsTo (hk : k ≤ endIndex) (X : TangentV)
    (t : Gauge W φ r B A) (R K : ℝ) : Prop :=
  let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
  ∀ (_ : ∀ᶠ u in 𝓝 w, t.Room u) (h : t.Room w) {y : ℝ} (_p : t.Shot y),
    -Critical.Budget.a*A ≤ y → y ≤ -b*A →
    t.BeforeShot w y (2*R) → h.Exclusion (t.grid.firstFace y) (crudePrice r) →
    (∀ l < t.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*t.grid.logPoint (l+1)+1)) →
    ∀ _ : t.Shot (Real.log (rad k)),
      h.Measured v (Shot.Sparse.velocity h v (d.follow h hk X))
        (t.grid.firstFace (Real.log (rad k))) (t.grid.firstFace y) K

variable {d} in
theorem SlabsTo.sensed {hk : k ≤ endIndex} {K : ℝ}
    (hm : d.SlabsTo hk X t R K)
    (hr : Regime C N θ) (he : Prefix s t)
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (hp : Slice.Wall t K) (ha : 1600*Board.sensorCost a K/b ≤ A) :
    d.SensedTo hk X t R := by
  intro hw h y p ha₀ h₁ hs he₀ hE g l hj
  exact h.measured_sensor _ _ p hp ha
    (d.follow_silent hr p h hw he hk X hlo hhi) (hm hw h p ha₀ h₁ hs he₀ hE g) hj
end Board
end Gauge
end Critical.Shield.Method.Vary
