import PaperAlignment.EarlierFaceEnergy
import Critical.SpatialRestartRelaySlot
import PaperAlignment.PowerLensOpeningSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulImmediateOpeningNormalulMildReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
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

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

variable {i l k : ℕ}



open Shot Tangent.FreeSum Alarm.OffBall
variable {r D v g : ℕ} {a₁ H κ G N₁ Q : ℝ} {X : TangentV} {E S : Set (ℕ → Ω)}
local notation "σ₀" => scaling w A (r₀) X


open Shot Rings

theorem opening_normal (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) (p : PT) :
    d.shortRowEntry hσ hk X e.bound e.arc p z =
      (((obsA).S^3:ℝ):ℂ)* -slotOutput (obsA) z (forward (r₀) w.2.1.2.1 X).2.1
        (d.supplied X hk (obs) z) (shortNormal (obsA) hσ p.1) (shortNormal (obsA) hσ p.2) := by
  change Reading.shortReport (obsA).positive hσ (d.runningRow hk X e.bound e.arc z) p = _
  rw [←d.face_supplied X hk (obs) z,lens_report_normal]
  change _ * (_ * ⟪_, Shot.sandwich (obsA) z (forward (r₀) w.2.1.2.1 X).2.1
    (d.driver hk X (obs) z) _⟫_ℂ) = _
  rw [Shot.entry]
  rfl

theorem opening_bound (hk : k ≤ endIndex) (X : TangentV)
    {r P E D : ℝ} (hP : 0 ≤ P)
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖ ≤ (obsA).S*D)
    (hT : Capped ((ν₀).restrict ((h₀).safe (obs))) 256 (d.supplied X hk (obs)) D)
    (hleg : ∀ z x, EarlyLeg (obsA) z (shortNormal (obsA) hσ x) x r P E)
    (p : PT) :
    Bound ((ν₀).restrict ((h₀).safe (obs))) 256
      (d.shortRowEntry hσ hk X e.bound e.arc p)
      (4*P^2*(obsA).S*(2*D)) := by
  obtain ⟨Y,hY,hy⟩ := hT
  have hn := hY.pos
  have hc : Bound ((ν₀).restrict ((h₀).safe (obs))) 256 (fun _ => D) D :=
    (Bound.constant (μ:=ν₀) (Real.norm_of_nonneg hn).le).mono_measure Measure.restrict_le_self
  have hs := (obsA).positive
  rw [two_mul]
  refine Capped.bound ((hc.add hY (by decide)).capped.weighted (by positivity) ?_)
    (d.shortRow_measured hσ hk X e.bound e.arc p).restrict
  filter_upwards [hy] with z hz
  rw [d.opening_normal e hσ hk X z p,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_neg]
  refine (relay_graph (obsA) z _ (d.supplied X hk (obs) z) hP hv
    (hleg z _) (hleg z _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl hz).trans (le_abs_self _)) (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
