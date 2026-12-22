import Critical.AnnulusFreeGradientDualIntegration
import Critical.AnnulusFreeGradientStablePairSurvey
import Critical.AnnulusFreeGradientOscillation
import Critical.AnnulusFreeGradientResponse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientPairMatchFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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

open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularGradientPairMatchSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientPairMatchBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum

open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

local notation "π₀" => coord (endLevel+1)
local notation "t₀" => 1/(ord:ℝ)
local notation "i₀" => level s N θ j

variable {κ Y : ℝ}

open Room (HeatedColumn column)

local notation "D₂" => Real.exp (-256*((historyExponent m+63)*A))

local notation "ε₀" => 1/N^12

open Room (ScaledEighth)


open Shot.Backheat Room
local notation "D₃" => Real.exp (-256*((historyExponent m+64)*A))

/-- A union of the exceptions for moments, energy and prefix control. The paired comparison
uses an unweighted Hilbert estimate, before amplification by N^12. -/
def ObservedPairs (hj : j < endIndex) (n : ℕ) (κ : ℝ) (t : UnitTorus) : Prop :=
  let a := d.site hj.le
  let ht : 0 < a.S/16 := by linarith only [a.positive]
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 3*(D₃) ∧
    (∀ᵐ z ∂ν₀, z ∉ E → z ∈ (h₀).safe (i₀) →
      (h₀).FullMoments (i₀) z κ (probeMoment N θ n) ∧
      ∀ x, ScaledEighth (column a z ht x) x (4*κ) (rad j) (gradientSize N θ) ∧
        ScaledSixteenth (column a z ht x) x 0 (rad j) N ∧
        ‖Spatial.Fourth.weightedColumn (16*κ) (rad j) x (column a z ht x)‖ ≤ N) ∧
    ∀ i : C₁, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
      z.1 ∉ E → z.2 ∉ E → z.1 ∈ (h₀).safe (i₀) → z.2 ∈ (h₀).safe (i₀) →
      ∀ p ∈ FreeSum.patch (t₀) (M*Real.log N) 0,
        let q := View.baseAt t i p
        (∀ x ∈ ({q.1,q.2} : Set UnitTorus),
          ‖column a z.1 ht x - column a z.2 ht x‖ ≤ 1/N^220) ∧
        ∀ u, (h₀).LocalChange (i₀) z.1 z.2
          (beams (endLevel+1) (tile t i) ((σ₁)/4) u) q.2 κ (rad j) ((σ₁)/16) N

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pair_separation {r : ℝ} (hr : 0 < r) (hk : 0 < κ) (hn : 1 ≤ N) (hm : 6 ≤ κ*M) :
    Real.exp (-(κ/8)*((256*(1+|M|)*Real.log N*r/16)/r)) ≤ 1/N^12 := by
  have hc : 12 ≤ 2*κ*(1+|M|) := by
    linarith only [hm,mul_le_mul_of_nonneg_left (le_abs_self M) hk.le,hk]
  have hi := mul_le_mul_of_nonneg_right hc (Real.log_nonneg hn)
  have he : -(κ/8)*((256*(1+|M|)*Real.log N*r/16)/r) = -(2*κ*(1+|M|)*Real.log N) := by
    field_simp
    ring
  rw [he]
  refine (Real.exp_le_exp.mpr (neg_le_neg hi)).trans_eq ?_
  rw [Real.exp_neg,show (12:ℝ) = ((12:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le hn),one_div]

end Board
end Gauge
end Critical.Shield.Method.Vary
