import Critical.TransitFineLater
import Critical.TransitFineStages

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Slice

structure WarmStages (s : Gauge W φ m B A) (K c : ℝ) : Prop where
  regular : Stages s K c
  balance : Balance s K
  start : 18*(1+6/β)^2 ≤ A

theorem warm_stages {H : ℝ} (h : HeatSource W φ m B H) (d : Alarm.Family m) :
    ∃ K : ℝ, ∀ c : ℝ, ∀ᶠ A in atTop, ∀ s : Gauge W φ m B A, WarmStages s K c := by
  obtain ⟨K,hK⟩ := stages h d
  refine ⟨K,fun c => ?_⟩
  filter_upwards [hK c,Slice.balance W φ m B K,eventually_ge_atTop (18*(1+6/β)^2)]
    with A hs he ht s
  exact ⟨hs s,he s,ht⟩

end Slice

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

/-- Strictly later samples of the heat-compressed velocity, with a cutoff-independent
bound on their number. The same chosen prefix of the actual motion is used on each grid. -/
def ThermalTo (hk : k ≤ endIndex) (X : TangentV)
    (t : Gauge W φ r B A) (R K : ℝ) : Prop :=
  let v := direction (reverseVelocity (r₀) w.2.1.2.1 X)
  ∀ (_ : ∀ᶠ u in 𝓝 w, t.Room u) (h : t.Room w) {y : ℝ} (_p : t.Shot y),
    -Critical.Budget.a*A ≤ y → y ≤ -b*A →
    t.BeforeShot w y (2*R) → h.Exclusion (t.grid.firstFace y) (crudePrice r) →
    (∀ l < t.grid.firstFace y, ∀ j, (ν₀).real (h.alarmCell l j) ≤
      Real.exp ((12/5)*t.grid.logPoint (l+1)+1)) →
    ∀ _ : t.Shot (Real.log (rad k)),
      h.Slots v (Shot.Sparse.velocity h v (d.follow h hk X))
        (Real.log (rad k)) (t.grid.firstFace y) K

variable {d} in
theorem ThermalTo.sensed {hk : k ≤ endIndex} {K c : ℝ} (hm : d.ThermalTo hk X t R K)
    (hr : Regime C N θ) (he : Prefix s t) (ha : A ≤ -w.1) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hx : X.1 = 1) (hv : ‖direction (reverseVelocity (r₀) w.2.1.2.1 X)‖ ≤ Real.exp (8*A))
    (hlo : Real.exp (-A/88) ≤ rad k) (hhi : rad k ≤ Real.exp (-A/90))
    (hu : d.UnderControl c) (hf : d.FineCurrent hk X) (hp : Slice.WarmStages t K c) :
    d.SensedTo hk X t R := by
  suffices hh : d.SlabsTo hk X t R K from
    hh.sensed hr he hlo hhi hp.regular.regular hp.regular.cap
  intro hw h y p ha₀ h₁ hs he₀ hE g
  have hx₀ : Real.log (rad k) ≤ -A/90 := (Real.log_le_iff_le_exp
    ((Real.exp_pos _).trans_le hlo)).mpr hhi
  have hx₁ : Real.log (rad k) < -β*A := by
    linarith only [hx₀,s.pos,mul_le_mul_of_nonneg_right d.small s.pos.le]
  exact d.ticks_later h hw hk X hp.balance ha hg hx hv he g hx₁ (hu hk hlo X hx hv) hf
    (by linarith only [hp.regular.length]) hp.start (hm hw h p ha₀ h₁ hs he₀ hE g)
end Board
end Gauge
end Critical.Shield.Method.Vary
