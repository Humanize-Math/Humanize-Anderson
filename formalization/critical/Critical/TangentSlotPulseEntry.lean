import Critical.TangentSlotPulseSupply
import Critical.TangentSlotOriginPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotPulseEntrySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseEntryBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)



theorem short_prefix_price (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (r : ℕ) (θ M : ℝ) {χ : ℝ} (hχ : 0 < χ) :
    ∀ᶠ N in atTop, ∀ {A C J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {a b : ℝ}, |a| ≤ N →
        |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let X := Tangent.Match.trial a b d₀.g x
      let H := d.request d₀ e.size x X j
      ∀ {i : ℕ} (hi : i < s.grid.k), i < level s N θ (j+1) → j ≤ r →
      ∀ (p : PT) (E : Set (ℕ → Ω)),
      let y := d.room.self_of_nhds.contact hi.le (s.grid.arc_right i)
      let hπ := (pause_le s N θ (j+1) i).trans hj
      Capped ((ν₀).restrict (d.slotSafe (j+1) E)) 128
        (pulseChange y 0 (d.supplied X hπ i) p)
        (strip χ A*H/(s.grid.t (i+1))^3) := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((initial_pulse_supply W φ m hB hp (initialWidth r) θ M
      (div_pos (offset_pos hχ) (by norm_num : (0:ℝ) < 4))).and
      (pulse_reserve (initialWidth r) hχ β))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (Room.startFactor B)]
    with N hn hn' A C J w s d hs hw j hj hsafe hc h hg hq a b ha hb x e d₀ X H
      i hi he hr p E y hπ
  obtain ⟨h₁,h₂⟩ := h₀' A (hn.trans d.fit.low)
  have ht {i} (hy : i < level s N θ (j+1)) := d.pulse_microscopic_time h hj hr (hn'.trans d.fit.low) hy
  have hp := h₁ d hw hj (pause_le s N θ (j+1) i)
    (ht (Finset.mem_Ico.mp (d.level_inside h hj)).2) hi (ht he) hsafe hc h hg hq ha hb x
  have hh : d.slotSafe (j+1) E ⊆ d.room.self_of_nhds.safe i := by
    rw [← hs.safe hi.le]
    exact fun _ hz => d.room.self_of_nhds.frozen_later he.le hz.1
  have hH : 0 ≤ H := d.request_pos d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le
  have htime : y.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-s.grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]
  have htm : y.S ≤ A^(initialWidth r)*s.startTime := by
    have hstart : s.grid.t 0 = s.startTime := s.grid.start
    exact htime.trans_le ((ht he).trans_eq (congrArg (fun t : ℝ => A^(initialWidth r)*t) hstart))
  have hpay := origin_pulse_price y (htime.trans_le (s.grid.unit _ hi)) p s.startTime_pos
    hH htm h₂ (hp.mono_measure (Measure.restrict_mono hh le_rfl))
  rw [htime] at hpay
  exact hpay

end Board
end Gauge
end Critical.Shield.Method.Vary
