import Critical.AnnulusFreeGradientSample
import Critical.AnnulusFreeGradientEntranceReady

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable [StandardBorelSpace Ω]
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

local instance annularGradientControlSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientControlBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def SensorPrices (j n : ℕ) (κ : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ D₃ ∧
    ∀ᵐ z ∂ν₀, z ∉ E → z ∈ (h₀).safe (level s N θ j) →
      (h₀).FullMoments (level s N θ j) z κ (probeMoment N θ n) →
        (h₀).EnergyBound (π₀) (level s N θ j) (w.2.1.2.1*gradientSize N θ) z ∧
        ∀ L, (h₀).beamLedger (endLevel+1) (level s N θ j) z (κ/8) (rad j)
          (w.2.1.2.1*gradientSize N θ) L

def TamePrefix (j n : ℕ) (K γ c C ξ : ℝ) : Prop :=
  ∃ h : (level s N θ j) ≤ s.grid.k, ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ D₃ ∧
    ∀ z ∉ E, (h₀).TightAt h z n K γ c C ξ

variable {γ c ξ : ℝ}

omit [StandardBorelSpace Ω] in
theorem sensor_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A M J : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M), 1 ≤ w.2.1.2.1 * A → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ →
        d.TamePrefix j n K γ c C ξ → d.SensorPrices j n κ := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp
    ((plane_universal (W:=W) (B:=B) φ m).and
      (link_reserve (W:=W) (φ:=φ) (B:=B) m hk C hd h₃ h₂))
  filter_upwards [charge_power m hk C n ht hu (κ/8),gradient_budget q.setup φ hk ht C 0,
    eventually_ge_atTop A₀,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate φ + sizeRate m.d.φ),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (8*κ)] with N hp hn hn' hA hL hR hA' A M J w s d hga hP j hj hpre
  obtain ⟨hZ,hz,he,hpb⟩ := hp
  obtain ⟨hs,E,hE,hμ,hz'⟩ := hpre
  obtain ⟨hh,hr,hε,hi⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hb := hc₂ (J:=n) hs hZ (hz.trans d.fit.low) (he.trans d.fit.low)
  refine ⟨E,hE,hμ,?_⟩
  filter_upwards [d.room.self_of_nhds.resolved_safe (s.grid.firstFace (-Critical.Budget.a*A)+1) hs] with z hres
  intro hv hs' hmol
  have hp := hz' z hv
  have hcost := hc₁ d.room.self_of_nhds hP.1 (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K hp.1
  have hlast (L : ℝ) := hp.rates hga hcost hC hξ (hA.trans d.fit.low)
    (hL.trans d.fit.low) (hR.trans d.fit.low) hk hκ (hA'.trans d.fit.low) h₄ h₁ d.fit.low
    hZ hpb hb (hr.trans hh) (d.fit.pos hj) (hr.trans (by linarith only [d.fit.pos hj]))
    hε hi (hres hs') hmol L
  exact ⟨(hlast 0).1,fun L => (hlast L).2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
