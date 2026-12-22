import Critical.AnnulusFreeGradientSource

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeRowUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem row_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hcover : RestartCover W φ m B K)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {κ θ : ℝ}, 0 < κ → 0 < θ → θ ≤ 1 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w.2.1.2.1 ≤ 1 → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ)
        [NeZero (Tangent.Radii.order N A θ j)] (v : View (Tangent.Radii.order N A θ j) N θ) {t : UnitTorus},
          v.old = (d.site hj.le).S → d.RawGradient hj v t κ (gradientSize N θ) (gradientSize N θ) →
            d.RowSource hj.le 3 := by
  filter_upwards [gradient_geometry W φ m hB family K hcover hc hT hh hδ hβ hg]
    with R hr
  filter_upwards [hr] with J hJ
  intro κ θ hk ht hu
  obtain ⟨C,_,h⟩ := hJ
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.mp h
  filter_upwards with M
  filter_upwards [gradient_budget q.setup φ hk ht C M,eventually_ge_atTop A₀] with N hn hn'
  intro A s w d hgain hone hP hThrough j hj
  intro _ v t hv hraw
  obtain ⟨hN,_,hφ,hD,_,hp,_,_⟩ := hn
  refine hraw.jump hj hv hgain hP hN hφ (h₀' A (hn'.trans d.fit.low) d hP hThrough hj.le)
    hk hD hD (pow_nonneg hD _) hp ?_
  have hd : gradientSize N θ ≤ A := by
    refine le_trans ?_ d.fit.low
    unfold gradientSize localCap
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hN] : (1:ℝ) ≤ N)
      (by linarith only [hu] : θ/8/512 ≤ 1)).trans_eq (Real.rpow_one N)
  exact (mul_le_of_le_one_left (pow_nonneg hD 3) hone).trans (pow_le_pow_left₀ hD hd 3)

end Board
end Gauge
end Critical.Shield.Method.Vary
