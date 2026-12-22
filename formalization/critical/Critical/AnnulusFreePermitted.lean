import Critical.TangentSlotStrict
import Critical.MeterSensorRadius

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePermittedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000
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

open TwoLoop.Return.Difference
open scoped ENNReal
local notation "PT" => UnitTorus × UnitTorus


/-- The extra cut can be taken to be the whole probability space. -/
def Permitted (m : Method q.setup) (A : ℝ) (P : ProbabilityMeasure Ω) (E : Set (ℕ → Ω)) : Prop :=
  (Seed.product P : Measure (ℕ → Ω)).real Eᶜ ≤ Real.exp (-256*((historyExponent m+63)*A))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem permitted_univ (m : Method q.setup) (A : ℝ) (P : ProbabilityMeasure Ω) :
    Permitted m A P Set.univ := by
  simp only [Permitted,compl_univ,measureReal_empty]
  exact (Real.exp_pos _).le

def FilteredAtEnd : Prop :=
  ∃ E, d.good = (h₀).safe (level s N θ endIndex) ∩ E ∧ Permitted m A P E

theorem filtered_rate {E : Set (ℕ → Ω)} (h : d.FilteredAtEnd)
    (hd : d.DecisionSignals) (hA : 1 ≤ A)
    (hb : (ν₀).real (d.slotSafe endIndex E)ᶜ ≤
      Real.exp (-256*(4*(frozenExponent q m.H K+64)*A))) :
    (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) := by
  obtain ⟨F,hF,hF'⟩ := h
  have he : level s N θ endIndex ≤ s.grid.k := (s.scheduled d.fit d.small le_rfl).bound
  rw [slotSafe,hd.safe he] at hb
  have hu : (ν₀).real ((h₀).safe (level s N θ endIndex))ᶜ ≤
      Real.exp (-256*(4*(frozenExponent q m.H K+64)*A)) :=
    (measureReal_mono (Set.compl_subset_compl.mpr Set.diff_subset)).trans hb
  have hc : historyExponent m+63 ≤ 4*(frozenExponent q m.H K+64) := by
    linarith only [historyExponent_nonneg m, frozenExponent_history m K]
  have hu' := hu.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (mul_le_mul_of_nonneg_right hc s.pos.le) (by norm_num : (-256:ℝ) ≤ 0)))
  rw [hF,Set.compl_inter]
  unfold Permitted at hF'
  refine (measureReal_union_le _ _).trans ((add_le_add hu' hF').trans ?_)
  rw [←two_mul,show -256*((historyExponent m+62)*A) =
    256*A + -256*((historyExponent m+63)*A) by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [hA,Real.add_one_le_exp (256*A)])
    (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary
