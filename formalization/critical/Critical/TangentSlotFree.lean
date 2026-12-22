import Critical.TangentSlotReturn
import Critical.TangentSlotPositions
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotFreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotFreeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotFreeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

open Alarm.Mass

def StopCharges (c : ℝ) (r : ℕ) : Prop :=
  ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
    ∀ x X : TangentV, ∀ {j : ℕ} (hj : j < endIndex),
    let z := h.geometry d.fit hg hq
    let P₀ := z.budget h.ready
    let H := d.request P₀ z.size x X j
    d.Scalable X H c → ∀ {i} (hi : i < s.grid.k), i < level s N θ (j+1) →
      ∀ {l : ℕ} (hl : l ≤ j), StopBand (s:=s) (N:=N) (θ:=θ) j r i l →
      ∀ (p : PT) {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (ν₀).restrict ((h₀).safe i) →
      let hℓ : l ≤ endIndex := hl.trans hj.le
      (∀ᵐ z ∂μ, d.absent hℓ i (s.grid.logPoint (i+1)) p z) →
      Capped μ 128 (d.pulseMark hℓ X ((h₀).contact hi.le (s.grid.arc_right i)) p)
        (A^(oldPower r)*H/(s.grid.t (i+1))^3)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem gate_time {s : Gauge W φ m B A} (hi : i < s.grid.k) :
    radiusTime (s.grid.logPoint (i+1)) = s.grid.t (i+1) := by
  have he := s.grid.logPoint_time (i+1)
  rw [min_eq_left hi,RealAxis.HeatSymbol.time,neg_neg] at he
  exact he

theorem stop_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) (r : ℕ), d.StopCharges (C:=C) c r := by
  obtain ⟨B₀,D,γ,_,_,hγ,h⟩ := earlier_pulse q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and ((cross_small hγ c D).and (thin_large.and
        (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),eventually_ge_atTop B₀]
    with N hn hn' hn''
  intro A θ M C s w d r hr hg hq x X j hj z p H hs i hi hi' l hl hv u μ _ hμ hℓ hy
  obtain ⟨h₂,h₃,h₄,hβ⟩ := h₀' A (hn.trans d.fit.low)
  let t := s.grid.logPoint (i+1)
  have he : t ≤ Real.log (Tangent.Radii.radius N A θ (j+1)) :=
    (s.grid.logPoint_mono hi').trans (s.scheduled d.fit d.small hj).arc.1
  have hh : t ≤ -A/100 := he.trans (d.radius_upper hj)
  have ha : 2 ≤ A := by linarith only [hn'.trans d.fit.low]
  have hw : radiusTime t = s.grid.t (i+1) := gate_time hi
  have hD := d.price_lag hr hg hq x X hj.le (r:=r+1) hl (Nat.le_succ_of_le hv.2.1)
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right ((d.charge_nn _ X).trans hD)
    (pow_pos s.pos (r+1))
  have hx := s.scheduled d.fit d.small hℓ
  have ht' : (d.site hℓ).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(Real.log (radius N A θ l))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact ((h₂ s).2.2 d.room.self_of_nhds hx.bound hx.arc).start
  have hs₁ : 4*(d.site hℓ).S ≤ radiusTime t := by rw [hw,d.site_time]; exact hv.2.2.2.1
  have hs₂ : radiusTime t ≤ A^(4*(r+2))*(d.site hℓ).S := by
    rw [hw,d.site_time]; exact hv.2.2.2.2
  have he' := h d hℓ X hs (h₂ s) hβ ha hv.2.2.1 hi.le (s.grid.arc_right i)
    (d.narrow hn' hj he) (h₄ hh) hs₁ u
    (hμ.trans (Measure.restrict_mono (Shot.later_safe d.room.self_of_nhds hv.2.2.1) le_rfl)) hy
  rw [←hw]
  exact he'.mono (reduced_price (hn''.trans d.fit.low) ha (d.site hℓ).positive
    (Alarm.Mass.pos t) (hw.trans_le (s.grid.unit _ hi)) hH
    (d.charge_nn _ X) hD (h₃ (d.site hℓ).positive ht') hs₂)

end Board
end Gauge
end Critical.Shield.Method.Vary
