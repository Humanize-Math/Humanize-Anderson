import Critical.TangentThermalLiving
import Critical.TangentThermalPresamples
import Critical.TangentThermalPretariff
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPreappliedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


def RoomPrices (n r : ℕ) : Prop :=
  ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2 * N ≤ 64),
    d.Sound n r → 2 ≤ θ*r →
    ∀ x X : TangentV, ∀ {j : ℕ} (hj : j+1 < endIndex), X.2.2.2 = x.2.2.2 →
    let z := h.geometry d.fit hg hq
    let P₀ := z.budget h.ready
    let H := d.request P₀ z.size x X (j+1)
    0 ≤ H → d.Scalable X H (2*historyExponent m+60) →
    d.LateStrip X hj n r H → d.RoughStrip X hj H

theorem room_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (n r : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.RoomPrices (C:=C) n r := by
  obtain ⟨γ,_,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (hy.and ((paid_panels (2*n*r)).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))))))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ),
    old_prices W φ m B (2*historyExponent m+60),eventually_ge_atTop (seedFactor q B)] with N hN hn ho ha
  intro A θ M C w s d h hg hq he hr x X j hj hv z P₀ H hh hs hf l hl t hx hu h₁ p
  obtain ⟨hw,hp,hk,hβ⟩ := h₀' A (hN.trans d.fit.low)
  have hc := hp d.room.self_of_nhds h₁ hx (hw s) (d.narrow hn hj hu.2)
  have hbad := hs.cloud_slot (lagged hj) h₁ hx (hw s) hβ hc p he.1 he.2 hh
  have hprice := d.panel_price he (ho (C:=C) d (2*n*r)) h hg hq x X hj hv
    (ha.trans d.fit.low) h₁ hl.1 hx hu p hs (hf l hl t hx hu p)
  have hgood := covered_slots (E:=d.outage n r) (d.panelEvent hj n r l t p)
    (d.panel_meas hj he h₁ t p) hprice (by
      intro z hz hne
      refine d.panel_exists h hj (by linarith only [hn]) hr hl.2 hx hu p hz ?_
      by_contra hf'
      exact hne (by simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem hf']))
  have h₂ : radiusTime t ≤ 1 := by
    have hu := d.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  refine (hgood.split hbad (by decide) ?_).mono (hk hh (Alarm.Mass.pos t) h₂)
  filter_upwards with z
  by_cases hz : z ∈ d.outage n r
  · rw [Set.indicator_of_mem hz]
    exact le_add_of_nonneg_left (norm_nonneg _)
  rw [Set.indicator_of_mem (Set.mem_compl hz)]
  exact le_add_of_nonneg_right (norm_nonneg _)

end Board
end Gauge
end Critical.Shield.Method.Vary
