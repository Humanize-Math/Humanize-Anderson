import Critical.TangentSweepTariff
import Critical.TangentSweepException
import Critical.TangentSweepChanges
import Critical.TransitPadBoard
import Critical.TransitFineBoard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepCoverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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

local instance sweepCoverageSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepCoverageBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


open Shot.Sparse

set_option maxHeartbeats 420000

def SweepCloud (n r : ℕ) (c : ℝ) : Prop :=
  ∀ l ≤ endLevel, ∃ E, MeasurableSet E ∧
    (ν₀).real E ≤ Real.exp (-256*((c+100)*A)) ∧ ∀ z ∈ (h₀).safe l ∩ Eᶜ,
    Cloud.CompactPast s.grid (fun r => (h₀).mask r z)
      l n (historyWidth (sweepLength n r)) A

theorem sweep_coverage (hc : 0 ≤ c) (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (hk : k ≤ endIndex)
    (hN : 40000 ≤ N) (hr : 2 ≤ θ*r) (hn : sweepLength n r ≤ k)
    (hcloud : d.SweepCloud n r c) (hh : d.SweepCharges c) (x X : TangentV) :
    let e := h.geometry d.fit hg hq
    let d₀ := e.budget h.ready
    let H := d.request d₀ e.size x X k
    d.Scalable X H c → d.SweepChanges hk X (sweepLength n r) H →
    ((k:ℝ)+1)*sweepPrice A (d.site hk).S H (sweepLength n r) ≤ Real.exp (-A/6)/8 →
    sweepRoughFee q B A (d.site hk).S * (4*Real.exp (c*A)*H)*Real.exp (-((c+100)*A)) ≤
      Real.exp (-A/6)/8 → d.FineCurrent hk X := by
  intro e d₀ H hs hu hp hb p
  have ha := s.pos
  have he : indices k ≤ endLevel := by
    rw [←level_end (s:=s) (N:=N) (θ:=θ)]
    exact d.level_le (Nat.le_refl (endIndex)) hk h
  obtain ⟨E,hE,hE',hz⟩ := hcloud _ he
  have hH : 0 ≤ H := d.request_pos d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hk
  have hd : ∀ i, ∀ hi : i < k, k ≤ i+sweepLength n r →
      d.charge (hi.le.trans hk) X ≤ A^(sweepLength n r+1)*H := by
    intro i hi ho
    exact d.price_lag h hg hq x X hk hi.le (by omega : k ≤ i+(sweepLength n r+1))
  have hS := (h₀).safe_meas (s.scheduled d.fit d.small hk).bound
  have hv := d.sweep_collect h hk (by linarith only [hN]) hr hn _ (hS.inter hE.compl)
    inter_subset_left hz hh hs hH hd hu p
  have hw := d.sweep_global hs hk (hN.trans d.fit.low) p
  have h₁ := Capped.sweep_exclusion hS hE hv hw (by positivity) hE'
  refine h₁.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [hp,hb]

end Board
end Gauge
end Critical.Shield.Method.Vary
