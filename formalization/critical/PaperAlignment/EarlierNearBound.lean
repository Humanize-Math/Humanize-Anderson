import PaperAlignment.EarlierNearGradient

/-! Payment of a separated motion and of the two-sample motion error. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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

open FreeSum
variable {X : TangentV} {H δ : ℝ}


def motionHeight (X : TangentV) (H : ℝ) (j : ℕ) (r κ δ : ℝ) :=
  (2*(r/rad j+2)+1)^2 * (allowance N θ)^6 * (N^θ)⁻¹ * N^δ *
    packing (κ/2) * (2*d.paperMajor X H j)

theorem motion_height_id (hg : 0 < w.2.1.2.1) (u : ℝ) :
    (w.2.1.2.1*N^δ*u)*(packing (κ/2) * d.motionPayment X H j (obsR)) =
      u*d.motionHeight X H j (obsR) κ δ := by
  conv_rhs => rw [←one_mul (u*d.motionHeight X H j (obsR) κ δ),←mul_inv_cancel₀ hg.ne']
  unfold motionHeight motionPayment
  ring

variable {E : Set (ℕ → Ω)}

theorem earlier_motion_off (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (hE : MeasurableSet E) (ha : d.MotionGradient e E κ (w.2.1.2.1*N^δ))
    (hb : d.MotionPaid hj X H) (u : PT) :
    Capped ((ν₀).restrict E) 128
      (fun z => Reading.report (obsA).positive (d.pointMotion e j X z) u)
      (Real.exp (-κ*(dist u.1 u.2/obsR))*d.motionHeight X H j (obsR) κ δ) := by
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have := zero_lt_one.trans d.fit.positive
  rw [←d.motion_height_id hg]
  exact d.motion_separation e hj X (by decide) hu hk (by positivity) Measure.restrict_le_self
    ((ae_restrict_iff' hE).mpr ha) b (fun i => (hb (Real.exp_pos _) b i).capped.mono_measure
      Measure.restrict_le_self) u

theorem earlier_motion_twin (hj : j < endIndex)
    (hu : obsR ≤ 1) (hk : 0 < κ) (hg : 0 < w.2.1.2.1)
    (ha : d.MotionGradient e E κ (w.2.1.2.1*N^δ))
    (hb : d.MotionPaid hj X H) (u : PT)
    (h : Regime C N θ) (ht : 0 < θ) (hl : Real.log N ≤ N^(θ/2))
    (hm : 2 ≤ m₀)
    (hn : m₀*obsR + motionWindow M N θ * rad j ≤ R)
    (hc : D ≤ κ*(m₀/2))
    (hμ : μ ≤ twins W (testing R u.1)) (hE : ∀ᵐ z ∂μ, z.1 ∈ E ∧ z.2 ∈ E)
    (hd : ∀ᵐ z ∂μ, ∀ t : dir,
      ‖Reading.jump (obsA) z.1 ((h₀).jointRate (π₀) (obs) z.1 t) u -
        Reading.jump (obsA) z.2 ((h₀).jointRate (π₀) (obs) z.2 t) u‖ ≤
        w.2.1.2.1*N^δ * ‖t‖ * Real.exp (-D)) :
    Capped μ 128 (fun z => Reading.report (obsA).positive (d.pointMotion e j X z.1) u -
        Reading.report (obsA).positive (d.pointMotion e j X z.2) u)
      (2*(Real.exp (-(D/2))*d.motionHeight X H j (obsR) κ δ)) := by
  obtain ⟨b⟩ := Seed.cover (Real.exp_pos y)
  have := zero_lt_one.trans d.fit.positive
  rw [←d.motion_height_id hg,two_mul,←mul_add,←mul_add]
  refine d.motion_difference e hj X (by decide) hu hk (by positivity) hc hμ u ?_ hd b
    (ae_mono hμ (d.earlier_velocity_inner b hj X h ht hl _ hm (Real.exp_pos _) hn))
    (hb (Real.exp_pos _) b)
  let hU := (OffBall.rawInfo W (testing R u.1)).le
  filter_upwards [hE,ae_mono hμ ((Twin.first ν₀ hU).quasiMeasurePreserving.ae ha),
    ae_mono hμ ((Twin.second ν₀ hU).quasiMeasurePreserving.ae ha)] with z hz h₁ h₂
  exact ⟨(h₁ hz.1).2,(h₂ hz.2).2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary