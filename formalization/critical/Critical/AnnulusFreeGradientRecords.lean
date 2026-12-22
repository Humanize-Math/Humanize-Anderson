import Critical.AnnulusFreeGradientDimensions
import Critical.AnnulusFreeGradientPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientRecordsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularGradientRecordsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientRecordsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

/-- Bounds for the physical inverse applied to a heat vector, including the
paired experiment where only the noise outside the indicated ball changes. -/
def RawGradient (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (κ G Z : ℝ) : Prop :=
  let ht : 0 < v.old/16 := by linarith only [v.active]
  let a := d.site hj.le
  ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ D₂ ∧
    (∀ᵐ z ∂ν₀, z ∉ S → z ∈ (h₀).safe (i₀) →
      (h₀).EnergyBound (π₀) (i₀) ((w.2.1.2.1)*G) z ∧
      (h₀).beamLedger (endLevel+1) (i₀) z κ (t₀) ((w.2.1.2.1)*G) ((σ₁)/8) ∧
      ∀ x, ScaledEighth (column a z ht x) x (4*κ) (t₀) Z) ∧
    ∀ i : C₁, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
      z.1 ∉ S → z.2 ∉ S → z.1 ∈ (h₀).safe (i₀) → z.2 ∈ (h₀).safe (i₀) →
      ∀ p ∈ FreeSum.patch (t₀) (M*Real.log N) 0,
        let q := View.baseAt t i p
        (∀ x ∈ ({q.1,q.2} : Set UnitTorus), ScaledEighth
          ((((ε₀)⁻¹:ℝ):ℂ) • (column a z.1 ht x - column a z.2 ht x))
            x (4*κ) (t₀) Z) ∧
        ∀ u, (h₀).gradientNearby (endLevel+1) (i₀) z.1 z.2
          (beams (endLevel+1) (tile t i) ((σ₁)/4) u) q.2
          ((ε₀)*((w.2.1.2.1)*G)) ((σ₁)/16)

variable {G Z : ℝ} {d} {t : UnitTorus}

theorem RawGradient.patterns [NeZero (ord)] (hj : j < endIndex) {v : View (ord) N θ}
    (h : d.RawGradient (j:=j) hj v t κ G Z)
    (hg : 0 ≤ w.2.1.2.1) (hw : w ∈ Plate β J A) (hn : 100 ≤ N) (ha : 1 ≤ A)
    (hφ : 2*φ.radius ≤ Real.exp (Real.log N / 100))
    (hu : θ ≤ 1) (hl : 1 ≤ Real.log N) (he : d.gradientGeometry j C)
    (hk : 0 < κ) (hd : decayPrice (div_pos hk (by norm_num : (0:ℝ) < 128)) ≤ N)
    (hm : 24 ≤ κ*M) (hG : 0 ≤ G) (hZ : 0 ≤ Z)
    (hY : 0 ≤ Y) (hp : Room.columnAllowance q.setup hk C G Z ≤ Y)
    (hv : decayVolume hk * Y ≤ (K₀)/16) (hc : cellPrice N M * Y ≤ (K₀)/16) :
    d.Patterns hj v t (w.2.1.2.1) κ Y := by
  obtain ⟨S,hS,hμ,hz,hz'⟩ := h
  obtain ⟨hr',ht',_⟩ := d.arm_radius hw hj hn hφ
  have hs : (i₀) ≤ s.grid.k := (s.scheduled d.fit d.small hj.le).bound
  have hr : 0 < t₀ := div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos _))
  have hs' : (d.site hj.le).S = (t₀)^2 := by rw [d.site_time,one_div,inv_order hj]
  have hk' : 0 < 4*κ := by positivity
  refine GradientReadings.patterns hj (C:=C) ?_ hg hw hn ha hφ hu hl he
  refine ⟨hk,hd,hm,hY,hv,hc,Room.baseMoment hk' (t₀) Z,
    Room.smoothingMoment (4*κ) (t₀) Z,(w.2.1.2.1)*G,mul_nonneg hg hG,
    Room.dimension_fee q.setup hk hr hr' hs' hZ hg he.2.1 hY hp,S,hS,hμ,?_,?_⟩
  · filter_upwards [hz] with z h₁ h₂ h₃
    obtain ⟨h₄,h₅,h₆⟩ := h₁ h₂ h₃
    exact ⟨h₄,h₅,fun x => (h₆ x).heat hs hr ht' hk'⟩
  intro i
  filter_upwards [hz' i] with z h₁ h₂ h₃ h₄ h₅ p hp
  obtain ⟨h₆,h₇⟩ := h₁ h₂ h₃ h₄ h₅ p hp
  exact ⟨fun x hx => (h₆ x hx).heat hs hr ht' hk',h₇⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
