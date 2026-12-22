import Critical.AnnulusFreeGradientControl
import Critical.AnnulusFreeGradientEvents
import Critical.TangentThermalSensorWidth
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientFreeActivationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



theorem energy_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : sensorWidth W φ m B K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (γ c C : ℝ),
      0 < γ ∧ 0 < c ∧ 0 ≤ C ∧ ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
        ∀ {j}, j ≤ Tangent.Radii.count N A θ →
          d.TamePrefix j n K γ c C (max 0 (historyExponent m+22)) := by
  have ha := charged_bands W φ q hB (le_max_left 0 (historyExponent m+22)) zero_lt_one K
    hw hL family hc hT hh hδ hβ hg
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually ha] with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hJ
  refine ⟨n,γ,c,C,hγ,hc,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with A h hl N θ M s w d hP hThrough j hj
  have he := s.scheduled d.fit d.small hj
  have hy := he.arc.1.trans (d.radius_upper hj)
  have hc : Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint (level s N θ j)) (2*R) :=
    fun i hi t hu h => hThrough i hi t hu (h.trans hy)
  obtain ⟨E,hE,hμ,ha⟩ := h d.room he.bound hP hy (fun g i hi =>
    g.stage_eq (hi.trans_le he.bound).le) hc
  refine ⟨he.bound,E,hE,hμ.trans ?_,ha⟩
  have hf : 256*(frozenExponent q m.H K+12) ≤
      (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
  have hq : 256*(historyExponent m+64) + 2 ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
    rw [frozenExponent_eq] at hf ⊢
    linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  have hx : 3 ≤ Real.exp (2*A) := by linarith only [hl,Real.add_one_le_exp (2*A)]
  refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hq s.pos.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
