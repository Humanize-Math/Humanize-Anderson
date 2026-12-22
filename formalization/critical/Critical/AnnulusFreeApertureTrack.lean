import Critical.AnnulusFreeApertureTower
import Critical.AnnulusFreeApertureCash
import Critical.AnnulusFreeApertureSums
import Critical.AnnulusFreeApertureCommutation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRangeCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleRangeCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRangeCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

structure TrackRates (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (g κ : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice positive ≤ N
  rare : ∀ i, ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
    (∀ᵐ z ∂ν₀, z ∉ E → ‖d.cellRate hj t i z‖ ≤ (K₀)/8*g/2) ∧ (ν₀).real E ≤ D₁
  cut : ∀ i k, Even.Bound (ν₀) 2 (fun z =>
    (d.cellRate hj t k z - d.fullRate hj v t k z).comp
      (beams (endLevel+1) (tile t i) ((σ₁)/16)))
        ((g/N^11 * Real.exp (-κ * FreeSum.separation t i k) +
          Real.sqrt ((D₁)*(M₀)/((K₀)/8*g/2))*(M₀))/2)
  outside : ∀ i k, (σ₁)/8 < dist (tile t i) (tile t k) →
    Even.Bound (ν₀) 2 (fun z => (d.fullRate hj v t k z).comp
      (beams (endLevel+1) (tile t i) ((σ₁)/16)))
        ((g/N^11 * Real.exp (-κ * FreeSum.separation t i k) +
          Real.sqrt ((D₁)*(M₀)/((K₀)/8*g/2))*(M₀))/2)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cap_small (hq : Shortage N θ M) (hu : θ ≤ 1) :
    localCap N θ ≤ N := by
  unfold localCap
  exact (Real.rpow_le_rpow_of_exponent_le hq.large (by linarith : θ/512 ≤ 1)).trans_eq
    (Real.rpow_one _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem track_maximum (hr : d.RowBudget) (hj : j < endIndex)
    (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :
    ‖d.cellRate hj t i z‖ ≤ M₀ := by
  have hh : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have ht := Turn.stop_nonneg
  have hc : cellPrice N M ≤ N := by
    refine le_trans ?_ (hq.budget.trans (cap_small hq hu))
    exact le_mul_of_one_le_left hh (by linarith only [ht])
  have he : N ≤ Real.exp A := d.fit.low.trans (by linarith only [Real.add_one_le_exp A])
  have hm : Shot.readingCost (M*Real.log N) ≤ Real.exp A * Real.exp A :=
    mul_le_mul (h₁.trans he) (hc.trans he) hh (Real.exp_pos A).le
  refine (d.cell_abs hr hj t i z).trans
    ((mul_le_mul_of_nonneg_right hm (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le)).trans_eq ?_)
  rw [Shot.speed,←Real.exp_add,←Real.exp_add]
  congr 1
  ring

variable {d} {κ : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem TrackRates.aperture (hj : j < endIndex) {v : View (ord) N θ} {t : UnitTorus}
    (h : d.TrackRates hj v t g κ)
    (hr : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hg : 0 < g) :
    ApertureBounds (ν₀) t (σ₁) ((K₀)/8*g) (M₀) κ (g/N^11) (D₁)
      (d.cellRate hj t) (d.fullRate hj v t) := by
  have hn := zero_lt_one.trans_le hq.large
  have hc := zero_lt_one.trans_le hq.low
  refine ⟨by positivity,by positivity,h.positive,by positivity,
    fun i => .of_forall fun z => d.track_maximum hr hj h₁ hq hu t i z,h.rare,?_,?_,?_⟩
  · exact fun i k _ => (h.cut i k).mono (by linarith only [(h.cut i k).pos])
  · exact fun i k hi => crossed_bound (F:=d.cellRate hj t k) (G:=d.fullRate hj v t k)
      (h.cut i k) (h.outside i k hi)
  exact fun i k hi => (h.outside i k hi).mono (by linarith only [(h.outside i k hi).pos])

end Board
end Gauge
end Critical.Shield.Method.Vary
