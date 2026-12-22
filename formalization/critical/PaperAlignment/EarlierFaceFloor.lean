import PaperAlignment.EarlierFaceMotion

/-! The microscopic parameter n for the trial may also be floor A. The two scaled reference coordinates need only have magnitude at most A. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceFloorUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


include d in
theorem trial_budget_floor (hw : w ∈ Plate β J A) (h : Regime C N θ)
    (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    {a b n₁ : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A) (hn₁ : 1 ≤ n₁) (hn₂ : n₁ ≤ A) (x : TangentV) :
    TrialBudget s w (r₀) (Tangent.Match.trial a b w.2.1.2.1 x)
      (A^6*trialInput w.2.1.2.1 n₁ x) := by
  have ht := d.origin_lower hw
  have hA := s.pos
  have h₁ : 2 ≤ A := by linarith only [s.large]
  have h₂ : 1 ≤ A := by linarith only [h₁]
  have hn := h.ready.large
  have hz : (A^2)⁻¹ ≤ w.2.1.2.1*n₁^(-1/50:ℝ) := by
    have h₃ : n₁⁻¹ ≤ n₁^(-1/50:ℝ) := by
      simpa only [Real.rpow_neg_one] using
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (-1:ℝ) ≤ -1/50))
    have h₄ : A⁻¹ ≤ w.2.1.2.1 := by rwa [← one_div,div_le_iff₀' hA]
    rw [←inv_pow,sq]
    exact mul_le_mul h₄ ((inv_anti₀ (zero_lt_one.trans_le hn₁) hn₂).trans h₃)
      (by positivity) hg.le
  have hu : ‖x‖ ≤ A^2 * trialInput w.2.1.2.1 n₁ x := (inv_mul_le_iff₀ (by positivity : 0 < A^2)).mp
    (match_size h₂ hz x)
  have hgu : w.2.1.2.1 ≤ 1 := (h.weak hg hq).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have he := matched_trial h₁ ha hb ((abs_of_pos hg).le.trans (hgu.trans h₂)) x
  exact d.trial_budget_from_norm hw ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg A))) (sq_nonneg A)).trans_eq (by ring))



end Board
end Gauge
end Critical.Shield.Method.Vary
end