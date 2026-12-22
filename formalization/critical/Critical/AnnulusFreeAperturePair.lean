import Critical.AnnulusFreeApertureTrack
import Critical.AnnulusFreeReceipt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCyclePairCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCyclePairCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCyclePairCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

variable {d} {κ : ℝ} {t : UnitTorus}

theorem TrackRates.pair [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N θ} (h : d.TrackRates hj v t g κ)
    (hr : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hg : 0 < g) (ha : 1 ≤ g*A)
    (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hh : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hi : d.Genuine hj X H t) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (he : ∀ᵐ z ∂ν₀, z ∈ H₁) :
    let Y := fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z
    let V := d.cellScreen hj t H₁ (σ₁) ((K₀)/8*g)
    Rectangle (ν₀) t (fun i j' z => V j' z (d.rowBasis hj t i) -
      v.raw t (d.rowTest hj.le z (d.rowBasis hj t i)) j') (g/N^6) ∧
    Rectangle (ν₀) t (fun i j' z => V j' z (Y i z) -
      v.raw t (d.rowTest hj.le z (Y i z)) j') (g*H/N^6/4) := by
  intro Y V
  have hn' := zero_lt_one.trans_le hq.large
  have hu' := h.aperture hj hr h₁ hq hu hg
  have hh' := aperture_rare hn d.fit.low (historyExponent_nonneg m) ha hq.low
    (Nat.cast_nonneg _) (d.fit.order_high hl hj)
  have he' := aperture_rate (Q:=g/N^11) hn hg.le (decayPrice_nn h.positive) h.small le_rfl hh'
  constructor
  · refine d.measured_basis hj v t he hm hq.scale hu' hi.unit ?_
    simp only [mul_one]
    exact he'.trans (div_le_div_of_nonneg_left hg.le (by positivity)
      (pow_le_pow_right₀ hq.large (by decide)))
  have hb : 0 ≤ (load₀).D j X + reserve N H/2 :=
    add_nonneg (d.reading_nonnegative X j hj.le).1 (by unfold reserve; positivity)
  have hb' : (load₀).D j X + reserve N H/2 ≤ 2*H := by
    have hu'' : N^(1/5000:ℝ)*N^(-1/8:ℝ) ≤ 1 := by
      rw [←Real.rpow_add hn']
      exact Real.rpow_le_one_of_one_le_of_nonpos hq.large (by norm_num)
    unfold reserve
    linarith only [mul_le_mul_of_nonneg_right hu'' hh,hh,hD]
  have hw := mul_nonneg (zero_le_one.trans hq.low) hb
  have hw' := (mul_le_mul (cap_small hq hu) hb' hb hn'.le).trans_eq
    (by ring : N*(2*H) = 2*N*H)
  refine d.measured_primitive hj v X t he hm hq.scale hu' hi.primitive hw ?_
  have h₀' := aperture_scale hn hg.le hh hw hw' he'
  simpa only [mul_assoc] using h₀'

end Board
end Gauge
end Critical.Shield.Method.Vary
