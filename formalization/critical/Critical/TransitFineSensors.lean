import Critical.TransitFineBoard
import Critical.TransitFilteredUp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineSensorsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Only responses on supports of the actual local activation enter here. -/
def SensedTo (hk : k ≤ endIndex) (X : TangentV)
    (t : Gauge W φ r B A) (R : ℝ) : Prop :=
  let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
  ∀ (_ : ∀ᶠ u in 𝓝 w, t.Room u) (h : t.Room w) {y : ℝ} (_p : t.Shot y),
    -Critical.Budget.a*A ≤ y → y ≤ -b*A →
    t.BeforeShot w y (2*R) → h.Exclusion (t.grid.firstFace y) (crudePrice r) →
    (∀ l < t.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*t.grid.logPoint (l+1)+1)) →
    ∀ _ : t.Shot (Real.log (rad k)),
      ∀ l ∈ Finset.Ico (t.grid.firstFace (Real.log (rad k))) (t.grid.firstFace y),
        Sensor (y:=y) h v (Shot.Sparse.velocity h v (d.follow h hk X)) l (markedAllowance b A v)

variable {d} in
theorem SensedTo.filtered {hk : k ≤ endIndex} {c : ℝ}
    (hm : d.SensedTo hk X t R)
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (hc : Even.Capped ν₀ 128 (d.current hk hk X) (Real.exp (c*A)))
    (hf : d.FineCurrent hk X) (he : Prefix s t)
    (hu : Shot.Threshold a 0 (5*A/4)) (ha : 4000000 ≤ A) (hl : Clearance A 0 c) :
    d.FilteredTo hk X t R := by
  intro hw h y p ha₀ h₁ hs he₀ hE g
  have hx₀ : -A/88 ≤ Real.log (rad k) := (Real.le_log_iff_exp_le
    ((Real.exp_pos _).trans_le hlo)).mpr hlo
  have hx₁ : Real.log (rad k) ≤ -A/90 := (Real.log_le_iff_le_exp
    ((Real.exp_pos _).trans_le hlo)).mpr hhi
  have hx₂ : Real.log (rad k) < -β*A := by
    linarith only [hx₁,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  have hy : -A/100 ≤ y := by unfold Critical.Budget.a at ha₀; linarith only [ha₀]
  have hy' := h₁.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr a.beta.le) s.pos.le)
  intro l hj
  refine ⟨hm hw h p ha₀ h₁ hs he₀ hE g l hj, fun _ => ?_⟩
  exact fine_pair p g h _ _ hu ha hx₀ hx₁ hy hy' hl
    (d.filtered_charge hk hx hv he h hw g hx₂ hc).operator
    (d.fine_current hk hx hv he h hw g hx₂ hf) l hj

end Board
end Gauge
end Critical.Shield.Method.Vary
