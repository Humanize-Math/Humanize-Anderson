import Critical.AnnulusFreeGradientRadii
import Critical.AnnulusFreeGradientLayout

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularGradientPhysicalSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientPhysicalBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def exposedSurface (hj : j < endIndex) (v : View (ord) N θ)
    (κ U T G : ℝ) (z : ℕ → Ω) : Prop :=
  (h₀).EnergyBound (π₀) (i₀) G z ∧
  (h₀).beamLedger (endLevel+1) (i₀) z κ (t₀) G ((σ₁)/8) ∧
  ∀ x, HeatedColumn s (i₀)
    (column (d.site hj.le) z (show 0 < v.old/16 by linarith only [v.active]) x) x
      (4*κ) (t₀) U T

/-- Bounds for the columns and noise response only on safe samples. -/
structure GradientReadings (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (g κ Y C : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ) < 128)) ≤ N
  wide : 24 ≤ κ*M
  size : 0 ≤ Y
  cost : decayVolume positive * Y ≤ (K₀)/16
  point_cost : cellPrice N M * Y ≤ (K₀)/16
  entries : ∃ U T G : ℝ, 0 ≤ G ∧
    ((d.site hj.le).base^2)⁻¹ *
      Room.packageCost q.setup (mul_pos (by norm_num : (0:ℝ) < 4) positive) (t₀) C T U
        (Real.exp (4*κ)*|w.2.1.2.1|) (q.setup.M*G) ≤ g*Y/(t₀)^6 ∧
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ D₂ ∧
      (∀ᵐ z ∂ν₀, z ∉ S → z ∈ (h₀).safe (i₀) → d.exposedSurface hj v κ U T G z) ∧
      ∀ i : C₁, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
        z.1 ∉ S → z.2 ∉ S → z.1 ∈ (h₀).safe (i₀) → z.2 ∈ (h₀).safe (i₀) →
        d.nearSurface hj v t i κ U T G (1/N^12) ((σ₁)/16) z.1 z.2

def gradientGeometry (j : ℕ) (C : ℝ) : Prop :=
  (ν₀).real ((h₀).safe (level s N θ j))ᶜ ≤ D₂ ∧ 0 ≤ C ∧
  ∃ (b : ℝ) (E : Set (ℕ → Ω)), 1 ≤ b ∧ ((level s N θ j):ℝ) ≤ b ∧
    MeasurableSet E ∧ (ν₀).real E ≤ 2*(D₂) ∧
    ∀ z ∉ E, ThinPrefix s.grid (fun i => (h₀).frozenMask i z) (level s N θ j) (b+2) C

variable {d} {t : UnitTorus}

theorem GradientReadings.patterns [NeZero (ord)] (hj : j < endIndex) {v : View (ord) N θ}
    (h : d.GradientReadings (j:=j) hj v t g κ Y C) (hg : 0 ≤ g)
    (hw : w ∈ Plate β J A) (hn : 100 ≤ N) (ha : 1 ≤ A)
    (hφ : 2*φ.radius ≤ Real.exp (Real.log N / 100))
    (hu : θ ≤ 1) (hl : 1 ≤ Real.log N) (he : d.gradientGeometry j C) :
    d.Patterns hj v t g κ Y := by
  obtain ⟨U,T,G,hG,hp,S,hS,hμ,hm,ht⟩ := h.entries
  obtain ⟨hs,hC,b,E,hb,hb',hE,hμ',hthin⟩ := he
  obtain ⟨hr,ht',hε⟩ := d.arm_radius hw hj hn hφ
  obtain ⟨h₁,h₂⟩ := d.arm_tail (j:=j) h.positive h.wide hu h.size h.point_cost
  have hk : (i₀) ≤ s.grid.k := (s.scheduled d.fit d.small hj.le).bound
  have hsafe : MeasurableSet ((h₀).safe (i₀)) := by
    rw [← (h₀).frozenSafe_eq hk]
    exact (h₀).frozenSafe_meas hk
  suffices d.GradientChecks hj v t g κ Y from
    WeightedColumnTests.patterns hj (GradientChecks.columns hj this hg) hg hl
  refine ⟨h.positive,h.small,h.wide,h.size,h.cost,h.point_cost,hr,ht',hε,b,C,U,T,G,
    1/N^12,(σ₁)/16,hb,hb',hC,hG,h₁,h₂,hp,S ∪ E ∪ ((h₀).safe (i₀))ᶜ,
    (hS.union hE).union hsafe.compl,?_,?_,?_,?_⟩
  · have hD : 4*(D₂) ≤ D₁ := by
      have hh : 4 ≤ Real.exp (256*A) :=
        le_trans (by linarith only [ha]) (Real.add_one_le_exp _)
      refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
      rw [←Real.exp_add]
      congr 1
      ring
    exact (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hμ hμ')) hs).trans
      ((le_of_eq (by ring)).trans hD))
  · exact fun z hz => Classical.byContradiction fun hy => hz (.inr hy)
  · filter_upwards [hm] with z hz hs'
    have h₃ : z ∉ S := fun hy => hs' (.inl (.inl hy))
    have h₄ : z ∉ E := fun hy => hs' (.inl (.inr hy))
    have h₅ : z ∈ (h₀).safe (i₀) := Classical.byContradiction fun hy => hs' (.inr hy)
    exact ⟨hthin z h₄,hz h₃ h₅⟩
  intro i
  filter_upwards [ht i] with z hz h₃ h₄
  exact hz (fun hy => h₃ (.inl (.inl hy))) (fun hy => h₄ (.inl (.inl hy)))
    (Classical.byContradiction fun hy => h₃ (.inr hy)) (Classical.byContradiction fun hy => h₄ (.inr hy))

end Board
end Gauge
end Critical.Shield.Method.Vary
