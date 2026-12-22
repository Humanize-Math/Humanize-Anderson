import Critical.AnnulusFreeGradientDifference
import Critical.AnnulusFreeGradientPanel

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientVerifiedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularGradientVerifiedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientVerifiedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

/-- The envelope and comparison costs use solution columns and insertion amplitudes.
No derivative of the screening operator appears in these costs. -/
structure WeightedColumnTests (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (g κ Y : ℝ) : Prop where
  positive : 0 < κ
  small : decayPrice (div_pos positive (by norm_num : (0:ℝ) < 128)) ≤ N
  wide : 24 ≤ κ*M
  size : 0 ≤ Y
  cost : decayVolume positive * Y ≤ (K₀)/16
  point_cost : cellPrice N M * Y ≤ (K₀)/16
  events : ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ D₁ ∧
    (∀ z ∉ S, z ∈ (h₀).safe (i₀)) ∧
    (∀ᵐ z ∂ν₀, z ∉ S → Nonempty ((h₀).GradientCharges (π₀) (i₀) z (d.site hj.le)
      (show 0 < v.old/16 by linarith only [v.active]) κ (t₀) (g*Y/(t₀)^6)
      (fun x u => beams (endLevel+1) x ((σ₁)/16) u) ((σ₁)/8))) ∧
    ∀ i : C₁, ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le,
      z.1 ∉ S → z.2 ∉ S → ∀ u,
        let a := beams (endLevel+1) (tile t i) ((σ₁)/4) u
        ∀ p ∈ FreeSum.patch (t₀) (M*Real.log N) 0,
        Nonempty ((h₀).PairCosts (π₀) (i₀) z.1 z.2 (d.site hj.le)
          (show 0 < v.old/16 by linarith only [v.active]) (4*κ) (t₀)
          (g*‖a‖/N^11/(t₀)^6) a (View.baseAt t i p))

variable {d} {t : UnitTorus}
theorem WeightedColumnTests.patterns [NeZero (ord)] (hj : j < endIndex) {v : View (ord) N θ} (h : d.WeightedColumnTests (j:=j) hj v t g κ Y)
    (hg : 0 ≤ g) (hn : 1 ≤ Real.log N) : d.Patterns (j:=j) hj v t g κ Y := by
  obtain ⟨S,hS,hp,hs,hcol,ht⟩ := h.events
  have h₀' : 0 < (ord:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hr : 0 < t₀ := div_pos one_pos h₀'
  have hL : 2*(t₀) ≤ (σ₁)/8 := by
    have hc : 16 ≤ (c₁)*Real.log N := by
      have hh := le_mul_of_one_le_right (show 0 ≤ c₁ by positivity) hn
      linarith only [hh,abs_nonneg M]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity)
  have hk : (i₀) ≤ s.grid.k := (s.scheduled d.fit d.small hj.le).bound
  have hy : 0 ≤ Y := h.size
  have hb : 0 ≤ g*Y/(t₀)^6 := by positivity
  have hv : 0 < v.old/16 := by linarith only [v.active]
  refine ⟨h.positive,h.small,h.wide,h.size,h.cost,h.point_cost,S,hS,hp,?_,?_⟩
  · filter_upwards [hcol,(h₀).gradient_charges (π₀) hk] with z hz hz'
    intro he
    obtain ⟨hc⟩ := hz he
    obtain ⟨h₁,h₂⟩ := hz' (hs z he) (d.site hj.le) hv h.positive.le hr hb hL hc
    constructor
    · intro u p
      refine (Complex.abs_re_le_norm _).trans ((h₁ u p).trans_eq ?_)
      rw [div_mul_eq_mul_div]
    intro i l hi u p hp
    refine (Complex.abs_re_le_norm _).trans
      ((h₂ (tile t i) (tile t l) hi u p hp.le).trans_eq ?_)
    unfold FreeSum.separation
    ring
  intro i
  let e := (OffBall.rawInfo W (closedBall (tile t i) ((σ₁)/4))).le
  have he := (h₀).expresses_safe (π₀) hk
  filter_upwards [ht i,(Twin.first (ν₀) e).quasiMeasurePreserving.ae he,
    (Twin.second (ν₀) e).quasiMeasurePreserving.ae he] with z hz h₁ h₂
  intro h₃ h₄ u a p h₅
  obtain ⟨hc⟩ := hz h₃ h₄ u p h₅
  exact (Complex.abs_re_le_norm _).trans
    (hc.diff (h₁ (hs _ h₃)) (h₂ (hs _ h₄)) (by have := h.positive; positivity) hr)

end Board
end Gauge
end Critical.Shield.Method.Vary
