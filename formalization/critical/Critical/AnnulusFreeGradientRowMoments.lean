import Critical.AnnulusFreeGradientPoint
import Critical.AnnulusFreeGradientActivation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeRowMomentsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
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

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

open Alarm.OffBall


open FreeSum

theorem row_from_moments (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : sensorWidth W φ m B K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hcover : RestartCover W φ m B K)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ,
    ∀ {κ θ : ℝ}, 0 < κ → 2*κ*m.C ≤ 1 → 0 < θ → θ ≤ 1 →
    ∀ᶠ N in atTop, ∀ {A M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w.2.1.2.1 ≤ 1 →
      1 ≤ w.2.1.2.1*A → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count N A θ),
        d.SensorMoments hj n κ → d.RowSource hj 3 := by
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hw
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  filter_upwards [gradient_geometry W φ m hB family K hcover hc hT hh hδ hβ hg,
    energy_prefix W φ m hB family K hw hL hc hT hh hδ hβ hg] with R hr hr'
  filter_upwards [hr,hr'] with J hJ hL'
  obtain ⟨C,_,h⟩ := hJ
  obtain ⟨n,γ,c,C',hγ,hc',hC,hprefix⟩ := hL'
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp (h.and hprefix)
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  refine ⟨n,?_⟩
  intro κ θ hk hκ ht hu
  filter_upwards [gradient_budget q.setup φ hk ht C 0,eventually_ge_atTop A₀,
    sensor_charges W φ m B K n hγ hc' hC hξ hk hκ hm ht hu] with N hn hn' hrates
  intro A M s w d hgain hone hga hP hThrough j hj hraw
  obtain ⟨hN,_,hφ,hD,_,hp,_,_⟩ := hn
  obtain ⟨hgeo,hpre⟩ := h₀' A (hn'.trans d.fit.low)
  have hs := hrates d hga hP hj (hpre d hP hThrough hj)
  refine hraw.jump hj hs hgain hP hN hφ (hgeo d hP hThrough hj) hk hD hp ?_
  have hd : gradientSize N θ ≤ A := by
    refine le_trans ?_ d.fit.low
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hN] : (1:ℝ) ≤ N)
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  exact (mul_le_of_le_one_left (pow_nonneg hD 3) hone).trans (pow_le_pow_left₀ hD hd 3)

end Board
end Gauge
end Critical.Shield.Method.Vary
