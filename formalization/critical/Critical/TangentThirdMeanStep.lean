import Critical.TangentThirdPass

/-! Transport through an annulus in the physical Fourier coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdMeanStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

def difference (X : TangentV) (j : ℕ) := d.meanField (j+1) X - d.meanField j X

/-- All three norms apply to one increment of the physical multiplier.
In particular, no inverse heat evolution acts on a differentiated norm. -/
structure MeanPass (X : TangentV) (j : ℕ) (g H : ℝ) : Prop where
  scalar : rad j ^ 2 * |d.difference X j 0| ≤ N^(1/5000:ℝ)*g*H
  projected : ‖Tangent.Match.project (d.difference X j)‖ ≤ N^(1/5000:ℝ)*g*H
  fourth : Fourth.Thermal.Estimate (rad (j+1)^2) (d.difference X j) (rad (j+1)^2 * (N^(1/5000:ℝ)*g*H))

variable {d}

theorem MeanPass.propagate (h : d.MeanPass X j g H) (hj : j < endIndex)
    (hr : Regime C N θ) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (hp : d.validMean X j) :
    let b := (hr.geometry d.fit hg hq).budget hr.ready
    let T := d.physicalReadings
    d.validMean X (j+1) ∧ |T.m j X - b.d j*T.m (j+1) X| ≤ b.a*b.g*H ∧
    ‖T.z j X - T.z (j+1) X‖ ≤ b.a*b.g*H ∧
    T.F (j+1) X ≤ b.C*b.d j*T.F j X + b.a*b.g*H := by
  intro b T
  have ht := d.fit.pos hj
  have hs := d.fit.pos hj.le
  unfold validMean at hp
  refine ⟨?_,?_,?_,d.reading_forward hr hg hq hc X hj hp h.fourth⟩
  · have hx := (hp.later (d.thermal_step hr hj)).add h.fourth
    rw [difference,add_sub_cancel] at hx
    unfold validMean
    rw [d.reading_fourth,Fourth.Thermal.cut_succ,Fourth.Thermal.limit,mul_div_cancel₀ _ (sq_pos_of_pos ht).ne']
    exact hx.sharp
  · unfold T
    rw [d.reading_mass j hj.le,d.reading_mass (j+1) hj]
    change |rad j ^ 2 * d.meanField j X 0 - ((rad (j+1) / rad j)^2)⁻¹ *
      (rad (j+1) ^ 2 * d.meanField (j+1) X 0)| ≤ N^(1/5000:ℝ)*g*H
    have hu := h.scalar
    rw [difference,Pi.sub_apply,abs_sub_comm,← abs_of_nonneg (sq_nonneg (rad j)),
      ← abs_mul,mul_sub] at hu
    rw [show ((rad (j+1) / rad j)^2)⁻¹ * (rad (j+1) ^ 2 * d.meanField (j+1) X 0) =
      rad j ^ 2 * d.meanField (j+1) X 0 by field_simp;ring]
    exact hu
  · unfold T
    rw [d.reading_matrix j hj.le,d.reading_matrix (j+1) hj,norm_sub_rev,← map_sub]
    exact h.projected

end Board
end Gauge
end Critical.Shield.Method.Vary


