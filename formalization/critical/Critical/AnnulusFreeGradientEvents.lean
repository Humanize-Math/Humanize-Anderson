import Critical.AnnulusFreeGradientDense
import Critical.AnnulusFreeGradientPhysical
import Critical.SpatialRestartSignal
import Critical.AnnulusConstantUse
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeEventsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem gradient_geometry (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hcover : RestartCover W φ m B K)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        ∀ {j}, j ≤ Tangent.Radii.count N A θ → d.gradientGeometry j C := by
  have hs := arbitrary_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hg hcover.1 hcover.2
  have hl := Room.gradient_plate W φ m hB family hc hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually hs,ht.eventually hl] with R hs hl
  filter_upwards [hs,hl] with J hs hl
  obtain ⟨C,γ,hC,_,hl⟩ := hl
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,hl] with A hs hl
  intro N θ M s w d hP hThrough j hj
  have he := s.scheduled d.fit d.small hj
  have hy := he.arc.1.trans (d.radius_upper hj)
  have hc : Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint (level s N θ j)) (2*R) :=
    fun i hi t hu h => hThrough i hi t hu (h.trans hy)
  have hp := restartPrice_lower m K
  have h₁ := hs d.room hP hThrough he (d.radius_upper hj)
  refine ⟨h₁.trans (Real.exp_le_exp.mpr ?_),hC,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hp s.pos.le,s.pos]
  obtain ⟨b,E,hb,hb',hE,hμ,ha⟩ := hl d.room he.bound hP hy
    (fun g i hi => g.stage_eq (hi.trans_le he.bound).le) hc
  refine ⟨b,E,hb,(le_max_left _ _).trans hb',hE,hμ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (by norm_num)),ha⟩
  have hf : 256*(frozenExponent q m.H K+12) ≤
      (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
  have hq : 256*(historyExponent m+63) ≤ 6*(plateDepth (frozenExponent q m.H K)).val := by
    rw [frozenExponent_eq] at hf ⊢
    linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  linarith only [mul_le_mul_of_nonneg_right hq s.pos.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
