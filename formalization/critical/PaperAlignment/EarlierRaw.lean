import PaperAlignment.EarlierPoint
import Critical.AnnulusBallTangent
import Critical.AnnulusBallCurrent
import Critical.AnnulusBallBound
import Critical.AnnulusBallSeed

/-! Direct derivative estimate for the actual bare operator. No intermediate boundary is needed. -/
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



def startEnvelope (s : Gauge W φ m B A) (a b : ℕ) (u : ℝ) :=
  4/β^2 * (8*(β+q.setup.potential*A^a+1) + A^(a+b)*s.startTime*u)

theorem bare_operator (hg : ‖w.2.1.2.1‖ ≤ 1) (hp : RateProbes s K)
    (hu : (d.point e).S ≤ 1)
    (hS : (d.point e).S ≤ A^i*s.startTime)
    (hr : (1+allGain m K)^(s.grid.firstFace y) ≤ A^j) (X : TangentV) :
    let V := forward (r₀) w.2.1.2.1 X
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (s.grid.firstFace y) →
      (d.point e).S*‖d.pointRow e (Nat.zero_le (endIndex)) X z‖ ≤
        startEnvelope s i j ‖(h₀).width z‖ * shortSize s V := by
  intro V
  have ha := s.pos
  have hb := q.beta
  have hc := q.setup.bound
  have ht := s.startTime_pos
  have hD := shortSize_nn s V
  have hV : ‖kinetic V.2.1‖ ≤ shortSize s V := le_add_of_nonneg_left (by positivity)
  have hM : q.setup.potential/s.startTime*(d.point e).S ≤ q.setup.potential*A^i :=
    (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ q.setup.potential/s.startTime)).trans_eq
      (by field_simp;ring)
  have h₁ := (d.point e).positive
  filter_upwards [(ae_restrict_iff' ((h₀).safe_meas e.bound)).mp
    ((h₀).tangentJet_eq d.room e.bound V)] with z hz hs
  have h₂ : ‖d.pointForce y (Nat.zero_le (endIndex)) X z‖ ≤
      A^j * shortSize s V * ‖(h₀).width z‖ := by
    unfold pointForce
    rw [d.U_first,Pi.zero_apply,sub_zero,hz hs]
    exact (early_vector (h₀) e.bound hg hp z V).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hD) (norm_nonneg _))
  have h₃ : 8*(β+q.setup.potential/s.startTime*(d.point e).S+1) ≤
      8*(β+q.setup.potential*A^i+1) := by linarith only [hM]
  rw [d.point_eq]
  refine (mul_le_mul_of_nonneg_left
    (Reading.short_sandwich (d.point e) z hu ((h₀).bounded e.bound (restore W z))
      V.2.1 (d.pointForce y (Nat.zero_le (endIndex)) X z)) h₁.le).trans ?_
  rw [← mul_assoc, mul_div_cancel₀ _ h₁.ne']
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul h₃ hV (norm_nonneg _) (by positivity))
      (mul_le_mul hS h₂ (norm_nonneg _) (by positivity)))
      (by positivity : 0 ≤ 4/β^2)).trans_eq ?_
  unfold startEnvelope
  rw [pow_add]
  ring

#print axioms bare_operator
end Board
end Gauge
end Critical.Shield.Method.Vary