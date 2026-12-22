import Critical.AnnulusFreeGradientNeighbour
import Critical.AnnulusFreeGradientVerified

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientChecksFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularGradientChecksSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientChecksBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def onSurface (hj : j < endIndex) (v : View (ord) N θ)
    (κ b C U T G : ℝ) (z : ℕ → Ω) : Prop :=
  ThinPrefix s.grid (fun i => (h₀).frozenMask i z) (i₀) (b+2) C ∧
  (h₀).EnergyBound (π₀) (i₀) G z ∧
  (h₀).beamLedger (endLevel+1) (i₀) z κ (t₀) G ((σ₁)/8) ∧
  ∀ x, HeatedColumn s (i₀)
    (column (d.site hj.le) z (show 0 < v.old/16 by linarith only [v.active]) x) x
      (4*κ) (t₀) U T

def nearSurface (hj : j < endIndex) (v : View (ord) N θ) (t : UnitTorus) (i : C₁)
    (κ U T G ε R : ℝ) (z z' : ℕ → Ω) : Prop :=
  let ht : 0 < v.old/16 := by linarith only [v.active]
  ∀ p ∈ FreeSum.patch (t₀) (M*Real.log N) 0,
    let q := View.baseAt t i p
    (∀ x ∈ ({q.1,q.2} : Set UnitTorus), HeatedColumn s (i₀)
      (((ε⁻¹:ℝ):ℂ) • (column (d.site hj.le) z ht x - column (d.site hj.le) z' ht x))
        x (4*κ) (t₀) U T) ∧
    ∀ u, (h₀).gradientNearby (endLevel+1) (i₀) z z'
      (beams (endLevel+1) (tile t i) ((σ₁)/4) u) q.2 (ε*G) R

/-- Only heat columns, the noise-amplitude ledger and observations of the masks
enter the two events. Their location and the field being measured are unchanged. -/
structure GradientChecks (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (g κ Y : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ) < 128)) ≤ N
  wide : 24 ≤ κ*M
  size : 0 ≤ Y
  cost : decayVolume positive * Y ≤ (K₀)/16
  point_cost : cellPrice N M * Y ≤ (K₀)/16
  half : (t₀) ≤ 1/2
  radius : Real.sqrt (s.grid.t (i₀)) ≤ 2*(t₀)
  seed : (h₀).data.i.ε * φ.radius ≤ (t₀)
  entries : ∃ b C U T G ε R : ℝ, 1 ≤ b ∧ ((i₀):ℝ) ≤ b ∧ 0 ≤ C ∧ 0 ≤ G ∧
    Real.exp (-(4*κ)*(R/(t₀))) ≤ ε ∧ 5*ε*Y ≤ 1/N^11 ∧
    ((d.site hj.le).base^2)⁻¹ *
      Room.packageCost q.setup (mul_pos (by norm_num : (0:ℝ) < 4) positive) (t₀) C T U
        (Real.exp (4*κ)*|w.2.1.2.1|) (q.setup.M*G) ≤ g*Y/(t₀)^6 ∧
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ D₁ ∧
      (∀ z ∉ S, z ∈ (h₀).safe (i₀)) ∧
      (∀ᵐ z ∂ν₀, z ∉ S → d.onSurface hj v κ b C U T G z) ∧
      ∀ i : C₁, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
        z.1 ∉ S → z.2 ∉ S → d.nearSurface hj v t i κ U T G ε R z.1 z.2

variable {d} {t : UnitTorus}
theorem GradientChecks.columns [NeZero (ord)] (hj : j < endIndex) {v : View (ord) N θ}
    (h : d.GradientChecks (j:=j) hj v t g κ Y) (hg : 0 ≤ g) :
    d.WeightedColumnTests hj v t g κ Y := by
  obtain ⟨b,C,U,T,G,ε,R,hb,hb',hc,hG,hε,hY,hp,S,hS,hμ,hs,hm,ht⟩ := h.entries
  have hr : 0 < t₀ := div_pos one_pos (Nat.cast_pos.mpr (NeZero.pos _))
  have hk : (i₀) ≤ s.grid.k := (s.scheduled d.fit d.small hj.le).bound
  have hκ := h.positive
  have hk' : 0 < 4*κ := by positivity
  refine ⟨hκ,h.small,h.wide,h.size,h.cost,h.point_cost,S,hS,hμ,hs,?_,?_⟩
  · filter_upwards [hm] with z hz hs'
    obtain ⟨ha,he,hl,hr'⟩ := hz hs'
    have h₁ := (h₀).package_ready hk hκ hr h.seed hG he hl
    have h₂ := (h₀).heated_gradient (π₀) hk hr h.half hb hb' hc h.radius ha hκ
      (mul_nonneg q.setup.nonneg hG) hr' h₁ hp
    rw [show (σ₁)/8/2 = (σ₁)/16 by ring] at h₂
    exact h₂
  have he := (Real.exp_pos _).trans_le hε
  have hq : ((d.site hj.le).base^2)⁻¹ *
      (5*ε * Room.plainPrice q.setup hk' (t₀) C T U w.2.1.2.1 G) ≤ g/N^11/(t₀)^6 := by
    have hm' : Room.plainPrice q.setup hk' (t₀) C T U w.2.1.2.1 G ≤
        Room.packageCost q.setup hk' (t₀) C T U (Real.exp (4*κ)*|w.2.1.2.1|)
          (q.setup.M*G) := by
      unfold Room.plainPrice Room.packageCost
      exact add_le_add (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))
        (Real.sqrt_nonneg _)) le_rfl
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm'
      (by positivity : 0 ≤ ((d.site hj.le).base^2)⁻¹)).trans hp)
      (by positivity : 0 ≤ 5*ε)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hY hg
    refine le_trans (b := g*(5*ε*Y)/(t₀)^6) (le_of_eq (by ring)) ?_
    exact (div_le_div_of_nonneg_right h₁ (by positivity)).trans_eq (by ring)
  intro i
  let e := (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le
  filter_upwards [ht i,(Twin.first (ν₀) e).quasiMeasurePreserving.ae hm,
    (Twin.second (ν₀) e).quasiMeasurePreserving.ae hm] with z hz hz₁ hz₂
  intro h₁ h₂ u a p hp'
  obtain ⟨ha,hv,_,hu⟩ := hz₁ h₁
  obtain ⟨ha',hv',_,hu'⟩ := hz₂ h₂
  obtain ⟨h₃,h₄⟩ := hz h₁ h₂ p hp'
  have heq : g*‖a‖/N^11/(t₀)^6 = g/N^11/(t₀)^6*‖a‖ := by ring
  rw [heq]
  exact (h₀).heated_neighbour hk hr h.half hb hb' hc h.radius hk' hG hε hv hv' ha ha'
    hu hu' h₃ (h₄ u) hq

end Board
end Gauge
end Critical.Shield.Method.Vary
