import PaperAlignment.AnchorCovariance
import PaperAlignment.AnchorIntegral
import PaperAlignment.AnchorRaw
import PaperAlignment.AnchorFree

/-! Regularity, one-motion identities, and heat transfer at the same block.
The coefficient of the free third-order transport is independent of the trial. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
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
open Tangent.Anchored Shot
local notation "Op" => UnitTorusOperator
variable {k : ℕ}
set_option Elab.async false

variable [HeatRatio]

def markedAt (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (n : ℕ) :=
  variation (n:=n) ν₀ (ordinary (d.site hj)) (tangent (d.site hj) (d.invVariation hj hk X))

def residualAt (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :=
  let a := d.site hj
  let V := d.invVariation hj hk X
  Anchored.remainder (mul_pos a.positive heatRatio_pos)
    (fourierMean a ν₀ V) (meanKernel a ν₀ V)

def regularAt (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) : Prop :=
  Continuous (d.residualAt hj hk X) ∧
  (∀ n : ℕ, n+1 ≤ 4 → Continuous (d.markedAt hj hk X n)) ∧
  Integrable (fun z => uvScaledExteriorWeight (rad j) 8 z * ‖d.residualAt hj hk X z‖) ∧
  ∀ n : ℕ, n+1 ≤ 4 → Integrable (fun z =>
    uvScaledExteriorWeight (rad j) 8 z * ‖d.markedAt hj hk X n z‖)

theorem measured_at {σ : ℝ} (hσ : 0 < σ) (hh : d.ShortPointOrders hσ X 128 H)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) :
    d.regularAt hj hk X := by
  let p := s.scheduled d.fit d.small hj
  let a := d.site hj
  have hc := div_nonneg q.setup.bound s.startTime_pos.le
  have hu : ∀ z, ‖a.b.V z‖ ≤ q.setup.potential/s.startTime :=
    fun z => (h₀).bounded p.bound (restore W z)
  have hd := d.invVariation_mem hσ hh hj hk
  exact ⟨remainder_continuous _ _ (mean_cont a (hd.integrable (by norm_num))),
    fun _ hn => contact_variation_cont a hc hu hd hn,finite_expenses a hc hu hd (rad j)⟩

def thirdDefect (hj : j < endIndex) (X : TangentV) :=
  transportError heatRatio (rad j) (rad (j+1))
    (d.markedAt hj.le hj X 2) (d.markedAt (j:=j+1) hj hj X 2)

def signedTransfer (D : ℝ) (hj : j < endIndex) (X : TangentV) : Prop :=
  d.anchoredU (j:=j+1) hj hj X ≤
    D*(rad j / rad (j+1))^2*d.anchoredU hj.le hj.le X + d.thirdDefect hj X

theorem transfer_anchored (hj : j < endIndex) (hr : Regime C N θ)
    (hb : d.RowBudget) (hf : d.beamPeak hj.le X ≠ ⊤)
    (hi : d.regularAt hj.le hj X) (hi' : d.regularAt (j:=j+1) hj hj X)
    {D : ℝ}
    (hD : ∀ {r R : ℝ}, 0 < r → r < R →
      ∀ f g : Relative 3 → ℂ, Continuous f → Continuous g →
      expense 3 R g ≤ D * (r/R)^2 * expense 3 r f + transportError heatRatio r R f g) :
    d.signedTransfer D hj X := by
  have hp := d.fit.pos hj.le
  have hs : rad j < rad (j+1) :=
    (one_lt_div hp).mp (lt_of_lt_of_le (by norm_num : (1:ℝ) < 16) (hr.bounds d.fit hj).1)
  have hm := (d.anchored_motion hj X hb hf).2.2.2.1
  unfold signedTransfer
  rw [hm]
  exact hD hp hs _ _ (hi.2.1 2 (by decide)) (hi'.2.1 2 (by decide))

end Board
end Gauge
end Critical.Shield.Method.Vary
end
