import Critical.AnnulusFreeGradientMatchedTest
import Critical.AnnulusFreeGradientMatchedView
import Critical.AnnulusFreeGradientUniform
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularGradientMatchedPostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem patterns_of_pairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hcover : RestartCover W φ m B K)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ (n : ℕ) {γ c C ξ κ θ : ℝ},
    0 < γ → 0 < c → 0 ≤ C → 22 ≤ ξ →
    0 < κ → 2*κ*m.C ≤ 1 → 0 < θ → θ ≤ 1 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        d.TamePrefix j n K γ c C ξ →
        (∀ᵐ t ∂(volume : Measure UnitTorus), d.ObservedPairs hj n κ t) →
        d.PointPatterns hj w.2.1.2.1 := by
  filter_upwards [gradient_uniform W φ m hB family K hcover hc hT hh hδ hβ hg] with R h
  filter_upwards [h] with J h
  intro n γ c C ξ κ θ hγ hc' hC hξ hk hκ ht hu
  filter_upwards [h (show 0 < κ/8 by positivity) ht hu,eventually_ge_atTop (6/κ)] with M h hM
  have hm : 6 ≤ κ*M := by rw [mul_comm];exact (div_le_iff₀ hk).mp hM
  filter_upwards [h,sensor_charges W φ m B K n hγ hc' hC hξ hk hκ m.size ht hu,
    sensor_pairs W φ m B K n hγ hc' hC hξ hk hκ m.size ht hu,
    sensor_cross W φ m B K n hγ hc' hC hξ hk hκ m.size ht hu,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 4)] with N h h₁ h₂ h₄ hn h₃
  intro A s w d hg' hP hThrough j hj hpre hraw
  have hga : 1 ≤ w.2.1.2.1*A := by rw [mul_comm];exact d.origin_lower hP
  have hcharges := h₁ d hga hP hj.le hpre
  have hpairs := h₂ d hg' hP hj.le hpre
  obtain ⟨v,hv⟩ := d.panel_view hj h₃
  have ho : 0 < Tangent.Radii.order N A θ j :=
    (Nat.mul_pos (by decide : (0:ℕ)<4) (d.grids (k:=j+1) hj).annulus).trans_le
      ((d.grids (k:=j+1) hj).cells ⟨j,Nat.lt_succ_self j⟩)
  letI : NeZero (Tangent.Radii.order N A θ j) := ⟨ho.ne'⟩
  refine ⟨v,hv,?_⟩
  filter_upwards [hraw] with t hp
  exact h d hg' hP hThrough hj v (hp.gradient hj hcharges hpairs
    (h₄ d hg' hP hj.le hpre) hn hk hm ht v hv)

end Board
end Gauge
end Critical.Shield.Method.Vary
