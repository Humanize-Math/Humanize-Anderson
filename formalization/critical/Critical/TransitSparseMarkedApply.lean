import Critical.TransitSparseRouteLedger
import Critical.AnnulusConstantUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseMarkedApplyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
end Gauge


open Lifts (MatrixData)
open Trajectory (activeStrip stateBox)
open Tangent Tangent.Match Tangent.Radii
open Tangent.Cylindrical.Local.Lattice

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {C θ : ℝ}

def OuterMarkedTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ M : ℝ) (hu : β ≤ 1/100000000)
    : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        ∃ (E : Set (ℕ → Ω)) (he : MeasurableSet E),
          ∀ hr : ∀ {k}, k ≤ Tangent.Radii.count N A θ →
            Prepared (lattice N A θ k) (annulus N θ) A (Tangent.Radii.window N M),
          (Gauge.Board.create p hu hw hr he).RouteLedger h hg hq n J R


theorem marked_to_cells (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hJ : 0 < J)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hmv : MovingProbes m)
    (htrip : ∀ᶠ A in atTop, Gauge.Board.Triple W φ m B J R A) :
    ∀ᶠ N in atTop, ∀ {θ M C : ℝ}, θ ≤ 1/400000 → Reading.charge ≤ C →
      Gauge.Covered W φ m B J R N →
      OuterMarkedTests W φ m B J R N C θ M hu → OuterCellTests W φ m B J R N C θ M hu := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (htrip.and (Gauge.Board.switch_ready W φ m B))
  filter_upwards [eventually_ge_atTop A₀,Gauge.Board.eventually_room,Gauge.Board.late_mixed R,
    Gauge.Shot.calibration_safe W φ m J R hu hclip] with N hN hroom hcost hs θ M C hθ hcharge hv hb
  intro n hn w hw hc A ha s hl hp h₁ h₂ h₃ hy h p hg hq
  obtain ⟨E,he,hE⟩ := hb n hn w hw hc A ha s hl hp h₁ h₂ h₃ hy h p hg hq
  obtain ⟨ht,hr⟩ := h₀ A (hN.trans p.low)
  refine ⟨E,he,fun hu' => ?_⟩
  let d := Gauge.Board.create p hu h₃ hu' he
  have hd : d.SafeCost := fun _ hk =>
    hs hv hc hl ha d.room p.high (d.radius_upper hk) (s.scheduled p hu hk) d.room.self_of_nhds
  exact d.marked_ledger h hg hq hJ hl hp ht (d.route_ledger h hg hq hd (hr s)
    hmv hp hy hθ hcost hroom hcharge (hE hu'))

theorem flights_of_marked (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (C : ℝ) (hC : 1 ≤ C)
    (J R : ℝ) (hu : β ≤ 1/100000000) (hJ : 0 < J)
    (hclip : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    (hgauge : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (f : ℕ) (len : ℕ → ℕ) (hmv : MovingProbes m)
    (htrip : ∀ᶠ A in atTop, Gauge.Board.Triple W φ m B J R A) :
    ∀ᶠ N in atTop, ∀ {θ M : ℝ}, θ ≤ 1/400000 → Reading.charge ≤ C →
      Gauge.Covered W φ m B J R N →
      Gauge.FlightRates W φ m B J R N C → Gauge.SlopeReady W φ m B J R N C hu →
      OuterMarkedTests W φ m B J R N C θ M hu → FlightTests W φ m B J R N C θ M hu f len := by
  filter_upwards [flights_of_cells W φ m B C hC R hgauge f len hmv,
    marked_to_cells W φ m J R hu hJ hclip hmv htrip] with N hf ht θ M hθ ha hc hr hs hw
  exact hf hθ hr hs (ht hθ ha hc hw)

end Critical.Shield.Method.Vary
