import Critical.TransitFilteredTests
import Critical.TransitFilteredSchedule

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredUpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def AssignedTo (hk : k ≤ endIndex) (X : TangentV)
    (t : Gauge W φ r B A) (R : ℝ) : Prop :=
  let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
  ∀ (_ : ∀ᶠ u in 𝓝 w, t.Room u) (h : t.Room w) {y : ℝ} (p : t.Shot y),
    -Critical.Budget.a*A ≤ y → y ≤ -b*A →
    t.BeforeShot w y (2*R) → h.Exclusion (t.grid.firstFace y) (crudePrice r) →
    (∀ l < t.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*t.grid.logPoint (l+1)+1)) →
    ∀ g : t.Shot (Real.log (rad k)),
      Shot.Sparse.Assigned p g h v (Shot.Sparse.velocity h v (d.follow h hk X))


variable {d} in
theorem FilteredTo.assign {hk : k ≤ endIndex} {c : ℝ}
    (hm : d.FilteredTo hk X t R)
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (hc : Even.Capped ν₀ 128 (d.current hk hk X) (Real.exp (c*A)))
    (hd : d.charge hk X ≤ 4*(1+C)*Real.exp (-6*A/25))
    (hp : w ∈ Plate b J A) (he : Prefix s t)
    (hr : Shot.Sparse.Schedule W φ r B J R (4*(1+C)) c A) :
    d.AssignedTo hk X t R := by
  intro hw h y p ha₀ h₁ hs he₀ ha g
  have hx₀ : -A/88 ≤ Real.log (rad k) := (Real.le_log_iff_exp_le
    ((Real.exp_pos _).trans_le hlo)).mpr hlo
  have hx₁ : Real.log (rad k) ≤ -A/90 := (Real.log_le_iff_le_exp
    ((Real.exp_pos _).trans_le hlo)).mpr hhi
  have hx₂ : Real.log (rad k) < -β*A := by
    linarith only [hx₁,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  have hu : -A/100 ≤ y := by unfold Critical.Budget.a at ha₀; linarith only [ha₀]
  exact hr p g h _ _ hp hu h₁ hx₀ hx₁ hs hw hd (d.filtered_charge hk hx hv he h hw g hx₂ hc)
    (hm hw h p ha₀ h₁ hs he₀ ha g)

structure FilteredReady (s : Gauge W φ m B A) (C c J R : ℝ) : Prop where
  middle : Nonempty (Gauge W φ m.half B A)
  main : Shot.Sparse.Schedule W φ m B J R (4*(1+C)) c A
  first : Shot.Sparse.Schedule W φ m.half B J R (4*(1+C)) c A
  second : Shot.Sparse.Schedule W φ m.half.half B J R (4*(1+C)) c A

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem filtered_ready (C c : ℝ) (hJ : 0 < J) (hR : 0 < R)
    (hh : PaddedTriple W φ m B J R) :
    ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, FilteredReady s C c J R := by
  filter_upwards [hh.middle, Shot.Sparse.schedule hJ hR (4*(1+C)) c hh.main,
    Shot.Sparse.schedule hJ hR (4*(1+C)) c hh.first,
    Shot.Sparse.schedule hJ hR (4*(1+C)) c hh.second] with A he h₁ h₂ h₃ s
  exact ⟨he,h₁,h₂,h₃⟩

def UnderControl (c : ℝ) :=
  ∀ {k} (hk : k ≤ endIndex), Real.exp (-A/88) ≤ rad k →
    ∀ X : TangentV, X.1 = 1 →
      ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A) →
      Even.Capped ν₀ 128 (d.current hk hk X) (Real.exp (c*A))

theorem under_control (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hp : m.Profiles) :
    ∃ c : ℝ, ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), A ≤ -w.1 → 0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
      w.2.1.2.1 ≤ 1 ∧ d.UnderControl c := by
  obtain ⟨c,_,he⟩ := early_ceiling W φ m B hp
  refine ⟨c,?_⟩
  filter_upwards [he,eventually_ge_atTop (64:ℝ)] with N hu hN A θ M s w d hl hx hs
  have hh : w.2.1.2.1 ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hN (sq_nonneg w.2.1.2.1),hs]
  exact ⟨hh,hu d (by linarith only [s.pos,hl]) (by rwa [Real.norm_of_nonneg hx.le])⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
