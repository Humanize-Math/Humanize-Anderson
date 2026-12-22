import Critical.AnnulusBallStats
import Critical.AnnulusFrozenStages
import Critical.AnnulusFrozenClosed
import Critical.TangentSlotSignals

/-! Compactness, activation and the localized conditional bound for the
single-reference implementation follow from the physical estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSurveyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem previous_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (h₁ : Clipping W φ (256*(c+11)+10) B) (h₂ : Clipping W φ (256*((u+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0, ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      d.FrozenSurvey k f n u χ c
        (d.room.self_of_nhds.frozenCloud (level s N θ k) n (f+2+2*(4*n))) := by
  filter_upwards [step_statistics W φ m hB family hc hu h₁ h₂ hT hh hδ hβ hg] with R ht
  filter_upwards [ht] with J hJ
  obtain ⟨n,hn,χ,hχ,hs⟩ := hJ
  refine ⟨n,hn,χ,hχ,fun f => ?_⟩
  let e := f+2+2*(4*n)
  filter_upwards [hs e] with A he N θ M s w d hd hp hy k hk
  let a := d.room.self_of_nhds
  obtain ⟨hv,hr,ha⟩ := he d hp hy hk
  have hb : level s N θ k ≤ s.grid.k := (s.scheduled d.fit d.small hk).bound
  have hmask (l : ℕ) (hl : l < level s N θ k) : a.frozenMask l = a.mask l :=
    funext fun z => (hd.mask (hl.trans_le hb) z).symm
  refine ⟨?_,a.frozenCloud_meas _ _ _,?_,fun _ hn => of_not_not hn,?_⟩
  · intro l hl i
    have hc' : a.frozenCell l i = a.alarmCell l i := by
      rw [a.frozenCell_eq,a.alarmCell_eq,hmask l hl]
    rw [hc',Room.alarmCell,m.readMask_real]
    refine (ha l hl i).trans (Real.exp_le_exp.mpr ?_)
    linarith only [d.radius_upper hk,s.pos]
  · refine (measureReal_mono ?_).trans hv
    intro z hz hprev
    apply hz
    intro j hj hj' x
    obtain ⟨t,ht,hd⟩ := hprev j hj hj' x
    refine ⟨t,ht,fun l hl hu y him hne => hd l hl hu y him ?_⟩
    change a.mask l z y ≠ 0
    rw [← hmask l (hl.trans_le hj)]
    exact hne
  · intro l hl ht
    rw [hmask l hl]
    exact hr l hl ht

end Board
end Gauge
end Critical.Shield.Method.Vary

