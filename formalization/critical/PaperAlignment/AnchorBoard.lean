import PaperAlignment.AnchorReadings
import PaperAlignment.AnchorInsertion
import PaperAlignment.PowerLensSlideBeamMark

/-! Block readings at a fixed observation radius, before or after a motion.
The observation index and the length of the motion prefix are independent. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance anchBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000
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
open Tangent.Anchored Shot
local notation "Op" => UnitTorusOperator
variable {k : ℕ}
set_option Elab.async false

def invVariation (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  (((d.site hj).base^2:ℝ):ℂ) • d.current hj hk X z

theorem invVariation_eq (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    let a := d.site hj
    d.invVariation hj hk X z =
      -(a.G z * (Shot.insertion a z (forward (r₀) w.2.1.2.1 X).2.1 + d.force hj hk X z * a.G z)) := by
  intro a
  unfold invVariation
  rw [d.current_eq hj hk X z]
  simp only [Shot.sandwich,smul_smul,←Complex.ofReal_mul,mul_neg,
    mul_inv_cancel₀ (sq_pos_of_pos (d.site hj).base_pos).ne',Complex.ofReal_neg,Complex.ofReal_one,
    neg_smul,smul_neg,one_smul]
  rfl

variable [HeatRatio]

def anchoredU (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :=
  thirdExpense (d.site hj) ν₀ (d.invVariation hj hk X) (rad j)

def anchoredF (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :=
  firstExpense (d.site hj) ν₀ (d.invVariation hj hk X) (rad j)

def anchoredPeak (hj : j ≤ endIndex) (X : TangentV) : ℝ≥0∞ :=
  ⨆ p, eLpNorm (d.beamInput hj hj X p) 128 ν₀

theorem beam_factor (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (p : Ends) (z : ℕ → Ω) :
    d.beamInput hj hk X p z =
      ((rad j ^ 6 : ℝ) : ℂ) * tangent (d.site hj) (d.invVariation hj hk X) p z := by
  change (((d.site hj).S^3:ℝ):ℂ) * _ = _
  rw [d.site_time hj,← pow_mul]
  rfl

theorem expense_positive (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    0 ≤ d.anchoredF hj hk X ∧ 0 ≤ d.anchoredU hj hk X :=
  expenses_nonneg (d.site hj) ν₀ (d.invVariation hj hk X) (d.fit.pos hj)

theorem anchoredU_move (hj : j < endIndex) (X : TangentV) (hb : d.RowBudget)
    (hi : ∀ p, Integrable (d.beamInput hj.le hj.le X p) ν₀) :
    d.anchoredU hj.le hj.le X = d.anchoredU hj.le hj X := by
  let a := d.site hj.le
  let c := ((a.S^3:ℝ):ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ a.positive.ne')
  apply U_preserved ν₀ (ordinary a) (tangent a (d.invVariation hj.le hj.le X))
    (tangent a (d.invVariation hj.le hj X)) (rad j) hc
  intro z
  exact (d.beam_cumulants hj X hb (Anchored.pairs z) (fun i => hi _)).2

end Board
end Gauge
end Critical.Shield.Method.Vary
end
