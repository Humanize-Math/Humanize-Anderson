import Critical.AnnulusFreeGradientStablePairCut

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientStableSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularGradientStableSurveySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularGradientStableSurveyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

def CrossPrices (j n : ℕ) (κ : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ D₃ ∧
    ∀ z ∉ E, ∀ z' ∉ E,
      (h₀).Resolved (endLevel+1) (level s N θ j) z →
      (h₀).Resolved (endLevel+1) (level s N θ j) z' →
      (h₀).FullMoments (level s N θ j) z κ (probeMoment N θ n) →
      (h₀).EnergyBound (π₀) (level s N θ j) (w.2.1.2.1*gradientSize N θ) z →
      (h₀).EnergyBound (π₀) (level s N θ j) (w.2.1.2.1*gradientSize N θ) z' →
      ∀ (a : Directions (endLevel+1)) x R, 0 ≤ R →
        Real.exp (-(κ/8)*(R/(rad j))) ≤ ε₀ →
        (h₀).LocalChange (level s N θ j) z z' a x κ (rad j) R N →
        (h₀).MovedPrice (level s N θ j) z z' a x κ (rad j) R N

variable {γ c ξ : ℝ}

omit [StandardBorelSpace Ω] in
theorem sensor_cross (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C)
    (ht : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ N in atTop, ∀ {A M J : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w ∈ Plate β J A →
      ∀ {j}, j ≤ Tangent.Radii.count N A θ →
        d.TamePrefix j n K γ c C ξ → d.CrossPrices j n κ := by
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
    eventually_ge_atTop (8*κ)] with N hp hn hn' hA hA' A M J w s d hga hP j hj hpre
  obtain ⟨hZ,hz,he,_⟩ := hp
  obtain ⟨hs,E,hE,hμ,hz'⟩ := hpre
  obtain ⟨hh,hr,_⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hc₁,hc₂⟩ := h₀' A (hn'.trans d.fit.low)
  have hb := hc₂ (J:=n) hs hZ (hz.trans d.fit.low) (he.trans d.fit.low)
  refine ⟨E,hE,hμ,?_⟩
  intro z hv z' hv' hres hres' hmol hb₁ hb₂ a x R hR hL hprice
  have hp := hz' z hv
  have hcost := hc₁ d.room.self_of_nhds hP.1 (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) (coord_le _) K hp.1
  have hw := hp.linked (hz' z' hv') hcost hC hξ (hA.trans d.fit.low)
    hk hκ (hA'.trans d.fit.low) hd.le h₄ h₁ hZ (hr.trans hh) hmol
  have hn₂ : 2 ≤ N := (by norm_num : (2:ℝ) ≤ 100).trans hn.1
  have hD : gradientSize N θ ≤ N := by
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hn₂] : (1:ℝ) ≤ N)
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  have hD' : 0 ≤ gradientSize N θ := by
    have := d.fit.positive
    unfold gradientSize localCap
    positivity
  exact hb.local_moved hs hp.2.1.active.1 hres hres' hw hga (mul_nonneg hga hD')
    (mul_le_mul_of_nonneg_left hD hga) hb₁ hb₂ hn₂ he (d.fit.pos hj) hR hL hprice

end Board
end Gauge
end Critical.Shield.Method.Vary
