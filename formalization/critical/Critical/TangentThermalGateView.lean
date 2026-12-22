import Critical.TangentThermalGateBudget
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateViewFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {E : Set (ℕ → Ω)} {t : ℝ} {o : ℕ}

def changeResponse (X : TangentV) (hi : i ≤ endIndex) (hj : j ≤ endIndex)
    (l : ℕ) (z : Z₀) :=
  ((Shot.factor A (r₀) w.2.1.2.1 X:ℝ):ℂ) •
    ((d.motion hi X).response l z - (d.motion hj X).response l z)

theorem shift_read (X : TangentV) (hi : i ≤ endIndex) (hj : j ≤ endIndex)
    (l : ℕ) (z : Z₀) (a : Contact (ℕ → Ω) β) (p : Ends) :
    Shot.changeJet a (d.force hi hi X) (d.supplied X hj l) p z =
      Shot.changeJet a (d.force hi hi X) (d.supplied X hi l) p z +
      Shot.changeJet a 0 (d.changeResponse X hi hj l) p z := by
  have he : d.supplied X hj l z - d.force hi hi X z =
      d.supplied X hi l z - d.force hi hi X z + d.changeResponse X hi hj l z := by
    unfold changeResponse
    rw [←d.updated_direction]
    abel
  rw [Shot.changeJet,he,ContinuousLinearMap.add_apply,inner_add_right]
  simp only [Shot.changeJet,Pi.zero_apply,sub_zero]

def GateView (n r : ℕ) (X : TangentV) (hj : j+1 < endIndex) (H : ℝ) : Prop :=
  ∀ l, ∀ hl : l ∈ Set.Icc (indices (j+1)) (indices (j+2)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime (j+1)) (rtime (j+2)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      let a := (h₀).contact h₁ hx
      ∀ p : Ends, ∀ i, ∀ hi : i ≤ j, j ≤ i+2*n*r →
        let hi' : i ≤ endIndex := hi.trans (by omega)
        let E := ((h₀).safe l \ d.outage n r) ∩ {z | d.absent hi' l b p z}
        d.GateRates X hi' E l p.2 (4*(2*n*r+2)) (Real.exp (A/8000)*H) ∧
        Capped ((ν₀).restrict E) 16
          (Shot.changeJet a 0 (d.changeResponse X hi' (lagged hj) l) p)
          (Real.exp (A/4000)*H/(radiusTime b)^3/2)

def GatePrices (n r : ℕ) (c : ℝ) : Prop :=
  Regime C N θ → ∀ {H : ℝ} {X : TangentV} {j : ℕ} (hj : j+1 < endIndex),
    2*n*r ≤ j → 0 ≤ H → d.Scalable X H c → d.GateView n r X hj H → d.LateStrip X hj n r H

theorem gate_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (n r : ℕ) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.GatePrices (C:=C) n r c := by
  obtain ⟨γ,hγ,hy⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((switch_ready W φ m B).and (hy.and (gate_costs m (4*(2*n*r+2)) hγ c)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)] with N hN hn
  intro A θ M C w s d hr H X j hj he hh hs hv l hl t hx hu h₁ p
  refine ⟨fun hk => False.elim (not_lt.mpr he hk),fun _ i hi h' => ?_⟩
  obtain ⟨h₁',h₂⟩ := hv l hl t hx hu p i hi h'
  obtain ⟨hw,hp,hk,hb⟩ := h₀' A (hN.trans d.fit.low)
  have hc := hp d.room.self_of_nhds h₁ hx (hw s) (d.narrow hn hj hu.2)
  have hS : radiusTime t ≤ 1 := by
    have hu := d.room.self_of_nhds.observation_time h₁ hx
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu
  have hf := (h₁'.contracted (p:=p) hr hs (d.fit.positive.le.trans d.fit.low)
    h₁ hx ((d.level_le (show j+1 ≤ Tangent.Radii.count N A θ by omega) (by omega : i ≤ j+1) hr).trans hl.1)
    (d.fee_ratio hr hj hi h' hu).2 (by positivity)
    (fun z hz => hz.1.1) hc hk).mono (hb (Alarm.Mass.pos t) hS hh)
  have hv := hf.add h₂ (by decide)
  rw [add_halves] at hv
  refine hv.major (.of_forall fun z => ?_)
  dsimp only
  rw [d.shift_read]

end Board
end Gauge
end Critical.Shield.Method.Vary
