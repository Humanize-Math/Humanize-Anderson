import PaperAlignment.PowerCrudeFreeFull
import Critical.AnnulusFreeRareLimit
import Critical.MeterSensorSignals
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeMotionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance pcFreeMotionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance pcFreeMotionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance pcFreeMotionVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

open Shot.Backheat Room

/-- Free transport with true centering in the original probability space.
The incoming scale, local estimates and motion are those of the annular construction. -/
theorem T_onemotion_free_center (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m) (K : ℝ)
    (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (c : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ 1/100000000) :
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, 
    ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A →
      d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) →
      (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) →
      d.SafeCost → d.Certified → Regime C N θ → 0 < w.2.1.2.1 → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H σ : ℝ}, 0 < H → 0 ≤ σ → H ≤ N*σ →
      (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X = 0 ∨
        σ ≤ readingLimit A*‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖) →
      (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        Shot.factor A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≤ Real.exp (8*A)*H) →
      d.FlatScale X H → d.Scalable X H c →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      (∀ i, j-(pdepth θ 32+1) ≤ i → i ≤ j → d.PulseSlope i (frozenExponent q m.H K)) →
      d.room.self_of_nhds.Activation (level s N θ j) (Real.exp (-A/50)) →
      (∀ k, k+1 = j → d.GreenReadings X k (N^(1/100:ℝ)*H) (greenChoice q).κ) →
      ∀ {D : ℕ} {c' : ℝ}, d.ShelterMeasures hj X H D c' → d.RemoteAlarm hj X H →
      d.RemoteStep hj X H → (∀ hj' : j < Tangent.Radii.count N A θ, w.2.1.2.1/4 ≤ |d.rowDen hj'|) →
      (∃ v : FreeSum.View (Tangent.Radii.order N A θ j) N θ, v.old = (d.site hj.le).S ∧
        ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t w.2.1.2.1 κ Y) →
      ∀ x : PT, Bound ν₀ 128 (d.freeCentered hj X x)
        (2*(d.propagationCost X j w.2.1.2.1 + reserve N H + Real.exp (-2*A)*H)) := by
  filter_upwards [actual_move W φ m hB family K hloc hh (sensor_jets W φ m B) c hθ hθ'] with M hM
  filter_upwards [hM,FreeSum.rare_volume,
    sampling_budget β hθ (hθ'.trans (by norm_num))
      (show 0 < 256*(1+|M|) by positivity),
    retention W φ m B hh,charged_moment W φ m B hh,
    eventually_ge_atTop (96:ℝ),eventually_ge_atTop (8*((2+1)+B+1)+2)] with N hm hvol hb hr hhi hn hB'
  intro A C J w s d hw he hrare hsc hcert h hg hw₁ X H σ hH hs' hwide hratio hσ₀
    hflat hv j hj hx hact hprev D c' hpair hal hstep hden hpat x
  have hc := hm hvol d d.sensor_signals hw he hrare hsc hcert h hg hw₁
    hH hs' hwide hratio hσ₀ hflat hv hj hx hact hprev hpair hal hstep hden hpat x
  have hw₀ : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have ho : 0 ≤ d.propagationCost X j w.2.1.2.1 + reserve N H := by
    have hu := (d.reading_nonnegative X j hj.le).1
    have hh := zero_lt_one.trans d.fit.positive
    unfold propagationCost reserve
    positivity
  have hv := d.moved_full hj X x hb.kernel.2 (hr d hw₀ hw₁)
    (hhi d hw₀ hw₁ X hflat.velocity) hflat.velocity (hn.trans d.fit.low)
    (hB'.trans d.fit.low) he hrare ho hc
  rw [two_mul]
  exact d.free_center_bound hj X x hv

end Board
end Gauge
end Critical.Shield.Method.Vary
end
