import Critical.TangentSlotSurveyClip
import Critical.SpatialRestartSignal
import Critical.SpatialRestartExclusion
import Critical.TangentSlotSieved
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotStrictFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem clip_for_stop {B : ℝ} {a b : ℝ} (h : Clipping W φ b B) (ha : a ≤ b) :
    Clipping W φ a B := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun i hi hg => (ht i hi hg).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add ha (le_refl 1))) i.length_pos.le))⟩

private theorem stopped_error {f n : ℕ} {u χ : ℝ} {E : Set (ℕ → Ω)}
    (hk : k ≤ endIndex) (hd : d.DecisionSignals) (hA : 1 ≤ A)
    (ht : (ν₀).real ((h₀).safe (level s N θ k))ᶜ ≤ Real.exp (-(restartPrice m K+2)*A))
    (h : d.FrozenSurvey k f n u χ (4*(frozenExponent q m.H K+64)) E) :
    d.FrozenSurvey k f n u χ (frozenExponent q m.H K+1) E ∧
    (ν₀).real (d.slotSafe k E)ᶜ ≤ Real.exp (-256*(4*(frozenExponent q m.H K+64)*A)) := by
  have hp := s.pos
  have he := slot_exponent m K
  constructor
  · refine ⟨h.activation,h.measurable,h.tail.trans (Real.exp_le_exp.mpr ?_),h.compact,h.cells⟩
    exact mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right (by linarith only [he]) hp.le) (by norm_num)
  have hk' : level s N θ k ≤ s.grid.k := (s.scheduled d.fit d.small hk).bound
  rw [slotSafe,hd.safe hk',Set.diff_eq,compl_inter,compl_compl]
  refine (measureReal_union_le _ _).trans ((add_le_add ht h.tail).trans ?_)
  rw [restartPrice]
  have e : -256*((4*(frozenExponent q m.H K+64)+11)*A) ≤
      -(1024*(frozenExponent q m.H K+64)+2)*A := by linarith only [hp]
  refine (add_le_add le_rfl (Real.exp_le_exp.mpr e)).trans ?_
  rw [←two_mul,show -256*(4*(frozenExponent q m.H K+64)*A) =
    2*A+ -(1024*(frozenExponent q m.H K+64)+2)*A by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hA,Real.add_one_le_exp (2*A)]) (Real.exp_pos _).le

theorem stopped_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {u : ℝ} (hu : 0 ≤ u) (hcover : RestartCover W φ m B K)
    (h₁ : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (h₂ : Clipping W φ (256*((u+1)+2)) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∃ χ > 0, ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {k}, k ≤ Tangent.Radii.count N A θ →
      let E := d.room.self_of_nhds.frozenCloud (level s N θ k) n (f+2+2*(4*n))
      d.FrozenSurvey k f n u χ (frozenExponent q m.H K+1) E ∧
      (ν₀).real (d.slotSafe k E)ᶜ ≤ Real.exp (-256*(4*(frozenExponent q m.H K+64)*A)) := by
  have he := slot_exponent m K
  have hd : 256*(frozenExponent q m.H K+12) ≤ (plateDepth (frozenExponent q m.H K)).val :=
    le_max_right _ _
  have hx := previous_survey W φ m hB family
    (by linarith only [he] : 0 ≤ 4*(frozenExponent q m.H K+64)) hu
    (clip_for_stop h₁ (by linarith only [he,hd])) h₂ hT hh hδ hβ hg
  have hs := arbitrary_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hg hcover.1 hcover.2
  have ht : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [hx,ht.eventually hs] with R h₃ h₄
  filter_upwards [h₃,h₄] with J h₅ h₆
  obtain ⟨n,hn,χ,hχ,hf⟩ := h₅
  refine ⟨n,hn,χ,hχ,fun f => ?_⟩
  filter_upwards [hf f,h₆,eventually_ge_atTop (1:ℝ)] with A h₇ h₈ hA N θ M s w d hd hw hy k hk
  exact d.stopped_error hk hd hA
    (h₈ d.room hw hy (s.scheduled d.fit d.small hk) (d.radius_upper hk))
    (h₇ d hd hw hy hk)

end Board
end Gauge
end Critical.Shield.Method.Vary
