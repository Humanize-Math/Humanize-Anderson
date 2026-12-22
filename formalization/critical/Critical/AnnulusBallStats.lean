import Critical.AnnulusBallLimit
import Critical.AnnulusConstantSmall
import Critical.TransitHeatFarActivation
import Critical.TransitCloudPadded

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallStatsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

theorem step_statistics (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (h₁ : Clipping W φ (256*(c+11)+10) B) (h₂ : Clipping W φ (256*((u+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0, ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      (ν₀).real (d.room.self_of_nhds.cloud (level s N θ k) n f) ≤ Real.exp (-256*((c+11)*A)) ∧
      d.room.self_of_nhds.RawCells (level s N θ k) χ (256*((u+1)+2)) ∧
      d.room.self_of_nhds.Activation (level s N θ k)
        (Real.exp ((12/5)*Real.log (Tangent.Radii.radius N A θ k))) := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (late_survey W φ m hB family (by positivity) h₁ hT hh hδ hβ hg),
    ht.eventually (raw_cells W φ m hB family (by positivity) h₂ hT hh hδ hβ hg),
    ht.eventually (late_activation_sharp W φ m hB family hT hh hδ hβ hg)] with R h₃ h₄ h₅
  filter_upwards [h₃,h₄,h₅] with J h₆ h₇ h₈
  obtain ⟨n,hn,h₆⟩ := h₆
  obtain ⟨χ,hχ,h₇⟩ := h₇
  refine ⟨n,hn,χ,hχ,?_⟩
  intro f
  filter_upwards [h₆ f,h₇,h₈] with A he hr ha N θ M s w d hp hs k hk
  let h := d.room.self_of_nhds
  let p := s.scheduled d.fit d.small hk
  let y := Real.log (Tangent.Radii.radius N A θ k)
  have hy : y ≤ -A/100 := d.radius_upper hk
  have hA := s.pos
  have hβ' := q.beta
  have hb : y ≤ -β*(A+1) := by
    refine hy.trans ?_
    linarith only [s.large,mul_le_mul_of_nonneg_right hβ (by linarith only [hA] : 0 ≤ A+1)]
  have hw : y ≤ -β*(-w.1) :=
    hb.trans (mul_le_mul_of_nonpos_left (hp.2.1.trans (add_le_add (Nat.floor_le hA.le) le_rfl)) (neg_nonpos.mpr hβ'.le))
  have hz : s.Shot (-A/100) := p.discounted_shot hβ le_rfl (by linarith only [hA]) hy
  have hu₀ : s.BeforeShot w (-A/100) (2*R) := fun i hi t h ht =>
    (s.ratio_le w i t _).mpr (hs i hi t h ht.le)
  have hu₁ : s.BeforeShot w y (2*R) := fun i hi t h ht => hu₀ i hi t h (ht.trans_le hy)
  refine ⟨?_, hr s p h hp hb hu₁ d.room,ha s p h hp hu₁ d.room (h.before_cells hw)⟩
  have hj : level s N θ k ≤ s.grid.firstFace (-A/100) := s.grid.first_le (hy.trans hz.arc.2)
  refine le_trans (measureReal_mono ?_) ((he s hz h hp le_rfl hu₀ d.room).trans_eq ?_)
  · intro z hz h'
    exact hz (fun i hi => h' i (hi.trans hj))
  congr 1
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

